from seedgraph import *
for i in [19]:
    cache=Path('obj/pass19.npy')
    p=np.load(cache)
    for k,v in {
       72:(-17.86,-12.85),79:(-18.72,-12.5),80:(-17.36,-12),
       70:(-7.65,-15.5),64:(-8.65,-15.3),59:(-9,-14.38),63:(-6.7,-14.85),58:(-7.25,-14.05),86:(-6.35,-15.88),91:(-6.85,-16.66),77:(-8.06,-16.0),87:(-9.16,-15.92),92:(-10.16,-15.66),98:(-11.1,-15.49),104:(-11.74,-14.8)
    }.items():p[k]=v
    np.save('obj/adjust19.npy',p)
    exec(open('planar.py').read().split('if __name__')[0].replace('obj/sample%d','obj/adjust%d').replace('obj/pass%d','obj/check%d'))
    clean(19)
    if Path('obj/clean19.npy').exists():
        exec(open('seedgraph.py').read().split("if __name__")[0].replace("cache=Path('obj/sample%d","cache=Path('obj/clean%d").replace('scale*1.16','scale*1.62'))
        draw(19,H=253)
