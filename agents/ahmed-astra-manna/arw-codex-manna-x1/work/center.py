from test import *
def vals(p,k):
    e=mn(law(p,k))-((k or 2)-1)/2
    return e@G(p)
def tests_center():
    for name,p,S,k,t in tests():
        q=pair(p,S,t);print(name,vals(p,k)[S]-vals(q,k))
if __name__=='__main__':tests_center()
