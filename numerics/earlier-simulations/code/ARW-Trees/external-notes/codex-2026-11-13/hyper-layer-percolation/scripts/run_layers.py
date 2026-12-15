#!/usr/bin/env python3
"""Model: FREE HJJ layer percolation lambda=1, common-environment adjacent
seeds (0,0),(1,0), and independent resampling of one intrinsic variable.
These experiments do not enforce wired ARW lift constraints and are not ARW
variance samples. No tail, width, column or path truncation is used.
"""
import argparse
import json
import os
import time
import numpy as np
from layer import ROOT,library,reference

def validate(seed):
    rng=np.random.RandomState(seed);lib=library();checked=0
    for n in [1,2,3,4,6]:
        for rep in range(20):
            cap=4096;slots=4
            widths=rng.randint(0,4,(n,cap)).astype(np.int64)
            gates=rng.randint(0,2,(n,cap,slots)).astype(np.uint8)
            for col in [0,1]:
                expected=reference(widths,gates,col);out=np.zeros((20000,n//64+1),dtype=np.uint64)
                value=lib.layer_fixed(n,col,cap,slots,widths,gates,len(out),out)
                assert value==max(s for r,s in expected)
                actual={(r,s) for r,row in enumerate(out) for s in range(n+1)
                        if int(row[s//64])&(1<<(s%64))}
                assert actual==expected
                checked+=1
    # The one-gate counterexample is checked cell by cell, not only in height.
    for n in [1,2,4,8,16]:
        widths=np.zeros((n,n+1),dtype=np.int64);gates=np.zeros((n,n+1,1),dtype=np.uint8)
        for k in range(n):gates[k,k,0]=1
        out=np.zeros((1,1),dtype=np.uint64)
        assert lib.layer_fixed(n,0,n+1,1,widths,gates,1,out)==n
        gates[0,0,0]=0
        assert lib.layer_fixed(n,0,n+1,1,widths,gates,1,out)==0
    widths=np.zeros((2,3),dtype=np.int64);widths[0,0]=1
    gates=np.zeros((2,3,2),dtype=np.uint8);gates[0,0,0]=1;gates[1,1,0]=1
    assert max(s for r,s in reference(widths,gates,row=0))==2
    assert max(s for r,s in reference(widths,gates,row=1))==1
    data=np.empty((200000,1,10),dtype=np.int64);lib.layer_pairs(1,len(data),seed+1,data)
    h=data[:,0,1:3]
    result={'seed':seed,'deterministic_full_set_comparisons':checked,'gate_cascade_cases':5,
            'vertical_order_counterexample':'heights 2 and 1 from rows 0 and 1',
            'one_step_samples':len(data),'one_step_seed':seed+1,
            'mean_X1':float(h[:,0].mean()),'exact_mean_X1':'2/3',
            'paired_height_disagreement':float((h[:,0]!=h[:,1]).mean()),
            'exact_paired_height_disagreement':'4/9',
            'full_set_disagreement':float(data[:,0,4].mean()),'exact_full_set_disagreement':'7/8'}
    with open(os.path.join(ROOT,'results','layer_validation.json'),'w') as f:json.dump(result,f,indent=2)
    print(json.dumps(result),flush=True)

def main():
    p=argparse.ArgumentParser();p.add_argument('--validate',action='store_true')
    p.add_argument('--sizes',type=int,nargs='+',default=[16,32,64,128])
    p.add_argument('--samples',type=int,default=1000)
    p.add_argument('--baselines',type=int,default=300)
    p.add_argument('--trials',type=int,default=4)
    p.add_argument('--gate-mode',choices=['path','read'],default='path')
    p.add_argument('--vertical-samples',type=int,default=1000)
    p.add_argument('--seed',type=int,default=2026111320)
    p.add_argument('--prefix',default='layer')
    args=p.parse_args()
    if args.validate:validate(args.seed);return
    lib=library()
    for n in args.sizes:
        started=time.time()
        pairs=np.empty((args.samples,n,10),dtype=np.int64)
        lib.layer_pairs(n,args.samples,args.seed+n,pairs)
        elapsed_pairs=time.time()-started
        inf=np.empty((args.baselines*args.trials*2,9),dtype=np.int64)
        lib.layer_influences(n,args.baselines,args.trials,int(args.gate_mode=='path'),args.seed+10000+n,inf)
        vertical=np.empty((args.vertical_samples,4),dtype=np.int64)
        lib.layer_vertical(n,args.vertical_samples,args.seed+20000+n,vertical)
        np.savez_compressed(os.path.join(ROOT,'results','{}_n{}.npz'.format(args.prefix,n)),
                            pairs=pairs,influences=inf,n=n,seed=args.seed+n,
                            influence_seed=args.seed+10000+n,baselines=args.baselines,trials=args.trials,
                            gate_mode=args.gate_mode,vertical=vertical,vertical_seed=args.seed+20000+n)
        summary={'n':n,'seed':args.seed+n,'influence_seed':args.seed+10000+n,
                 'samples':args.samples,'baselines':args.baselines,'trials':args.trials,
                 'pair_seconds':elapsed_pairs,'all_seconds':time.time()-started,
                 'mean_height':float(pairs[:,-1,1].mean()),
                 'var_height':float(pairs[:,-1,1].var(ddof=1)),
                 'height_disagreement':float((pairs[:,-1,1]!=pairs[:,-1,2]).mean()),
                 'height_difference_squared':float(((pairs[:,-1,1]-pairs[:,-1,2])**2).mean()),
                 'full_set_disagreement':float(pairs[:,-1,4].mean()),
                 'mean_minimal_gap':float(pairs[:,-1,3].mean())}
        if args.vertical_samples:
            summary['vertical']={'samples':args.vertical_samples,'seed':args.seed+20000+n,
                                 'mean_difference':float(vertical[:,2].mean()),
                                 'mean_difference_squared':float((vertical[:,2]**2).mean()),
                                 'reversed_height_order_probability':float((vertical[:,2]<0).mean())}
        for kind,label in [(2 if args.gate_mode=='path' else 0,'gates'),(1,'widths')]:
            d=inf[inf[:,0]==kind];delta=d[:,8]-d[:,7]
            summary[label]={'sum_p':float(np.mean(d[:,4]*(delta!=0))),
                            'sum_b':float(np.mean(d[:,4]*delta.astype(float)**2)),
                            'max_observed_change':int(np.abs(delta).max())}
        print(json.dumps(summary),flush=True)

if __name__=='__main__':main()
