
function rw_stabilize!(A, T)
    row, col = findn(A.>0);
    N = size(A,1)
    while(true)
        for i in 1:length(row)
        	x = row[i]; y = col[i]; 
        	A[x,y]-=1;
        	T[x,y]+=1;
    		coin_flip = rand()
        	if(coin_flip < 1/4) 
        		if(x > 1) A[x - 1, y] +=1 ; end
		    elseif(coin_flip < 1/2) 
		    	if(x < N) A[x + 1, y] +=1; end
		    elseif(coin_flip < 3/4) 
		    	if(y > 1) A[x, y-1] += 1; end; 
		    else
		    	if(y < N) A[x, y+1] +=1; end; 
		    end
		end
        row, col = findn(A.>0);
        if(length(row) == 0) break; end; 
    end
end




num_N = 50; 
N_s = linspace(50,500,num_N)
N_s = Int.(round.(N_s));
zz = zeros(num_N)
zz2 = zeros(num_N)


for k in 1:num_N
	N = N_s[k]
	A = ones(N,N)
	T =zeros(A)
	rw_stabilize!(A, T)
	zz[k]=maximum(T);
	zz2[k]=sum(T)
end