import sys
def weights(s,up):
    B=10**8
    v=B**1000*3**s
    for t in range(1,25):
        l,h=0,2*B
        while h-l>1:
            c=(l+h)//2
            if (c**1000<<(s*t))<=v:l=c
            else:h=c
        yield l+up
if __name__=='__main__':print(*weights(*map(int,sys.argv[1:])))
