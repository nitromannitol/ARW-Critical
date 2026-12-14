from line_figure import *
def show_arcs(alpha,lower,upper,n,N,thresh):
    W,H=456,260
    q=[]
    for i,e in series(alpha,N*n,lower,upper):
        a=.25
        print(i,len(e),len(set(y for x,y,u,v in e)|{0}),max(i for x,y,i,j in e),sum(abs(x-y)>=thresh for x,y,i,j in e))
        q.append('q 1 0 0 1 %d %d cm\n'%(W*(i%n),H*(N-i//n-1)))
        q.append(paint(e,W,H,'arc',thresh))
        q.append('Q\n')
    buildPDF("obj/options.pdf",n*W,N*H,''.join(q))
show_arcs(.25,390,830,4,5,2**15)

