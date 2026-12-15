function stoch_stabilize_torus_lazy!(A, T)
    row, col = findn(A.>3);
    N = size(A,1)
    while(true)
        for i in 1:length(row)
        	x = row[i]; y = col[i]; 
        	A[x,y]-=4;
        	T[x,y]+=1;
        	for kk in 1:4
        		coin_flip = rand()
            	if(coin_flip < 1/5) 
            		if(x > 1) A[x - 1, y] +=1 ; 
                    else A[N,y]+=1 end; 
			    elseif(coin_flip < 2/5) 
			    	if(x < N) A[x + 1, y] +=1; 
                    else A[1,y]+=1; end;
			    elseif(coin_flip < 3/5) 
			    	if(y > 1) A[x, y-1] += 1;
                    else A[x,N]+=1; end; 
			    elseif(coin_flip < 4/5)
			    	if(y < N) A[x, y+1] +=1; 
                    else A[x,1]+=1; end; 
                else
                    A[x,y]+=1; 
			    end
			end
		end
        row, col = findn(A.>3);
        if(length(row) == 0 || all(T.>1) == true) break; end; 
        #if(length(row) == 0) break; end; 
    end
end


function stoch_stabilize_torus!(A, T)
    row, col = findn(A.>3);
    N = size(A,1)
    while(true)
        for i in 1:length(row)
            x = row[i]; y = col[i]; 
            A[x,y]-=4;
            T[x,y]+=1;
            for kk in 1:4
                coin_flip = rand()
                if(coin_flip < 1/4) 
                    if(x > 1) A[x - 1, y] +=1 ; 
                    else A[N,y]+=1 end; 
                elseif(coin_flip < 2/4) 
                    if(x < N) A[x + 1, y] +=1; 
                    else A[1,y]+=1; end;
                elseif(coin_flip < 3/4) 
                    if(y > 1) A[x, y-1] += 1;
                    else A[x,N]+=1; end; 
                elseif(coin_flip < 1)
                    if(y < N) A[x, y+1] +=1; 
                    else A[x,1]+=1; end; 
               end
            end
        end
        row, col = findn(A.>3);
        if(length(row) == 0 || all(T.>1) == true) break; end; 
        #if(length(row) == 0) break; end; 
    end
end

function stoch_stabilize!(A, T)
    row, col = findn(A.>3);
    N = size(A,1)
    while(true)
        for i in 1:length(row)
            x = row[i]; y = col[i]; 
            val = floor(A[x,y]/4);
            A[x,y]-=4*val
            T[x,y]+=val
            for kk in 1:(4*val)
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
        end
        row, col = findn(A.>3);
        if(length(row) == 0) break; end; 
    end
end

function parallel_topple_torus!(A,T)
    row, col = findn(A.>3);
    N = size(A,1)
    for i in 1:length(row)
        x = row[i]; y = col[i]; 
        A[x,y]-=4;
        T[x,y]+=1;
        for kk in 1:4
            zz = rand(1:4)
            if(zz==1) 
                if(x > 1) A[x - 1, y] +=1 ; 
                else A[N,y]+=1 end; 
            elseif(zz==2) 
                if(x < N) A[x + 1, y] +=1; 
                else A[1,y]+=1; end;
            elseif(zz==3) 
                if(y > 1) A[x, y-1] += 1;
                else A[x,N]+=1; end; 
            elseif(zz==4)
                if(y < N) A[x, y+1] +=1; 
                else A[x,1]+=1; end; 
            end
        end
    end
end

function force_parallel_topple_torus!(A,T)
    N = size(A,1)
    for x in 1:N 
        for y in 1:N
            A[x,y]-=4;
            T[x,y]+=1;
            for kk in 1:4
                zz = rand(1:4)
                if(zz==1) 
                    if(x > 1) A[x - 1, y] +=1 ; 
                    else A[N,y]+=1 end; 
                elseif(zz==2) 
                    if(x < N) A[x + 1, y] +=1; 
                    else A[1,y]+=1; end;
                elseif(zz==3) 
                    if(y > 1) A[x, y-1] += 1;
                    else A[x,N]+=1; end; 
                elseif(zz==4)
                    if(y < N) A[x, y+1] +=1; 
                    else A[x,1]+=1; end; 
                end
            end
        end
    end
end


function force_parallel_topple!(A,T)
    N = size(A,1)
    for x in 1:N 
        for y in 1:N
            A[x,y]-=4;
            T[x,y]+=1;
            for kk in 1:4
                zz = rand(1:4)
                if(zz==1) 
                    if(x > 1) A[x - 1, y] +=1 ; end
                elseif(zz==2) 
                    if(x < N) A[x + 1, y] +=1; end
                elseif(zz==3) 
                    if(y > 1) A[x, y-1] += 1;end
                elseif(zz==4)
                    if(y < N) A[x, y+1] +=1;  end
                end
            end
        end
    end
end



N = 300
A = 4*ones(N,N)
T = zeros(A)


for k in 1:N 
    force_parallel_topple!(A,T)
end


close("all")
N = 1000; 
num_m = 50; 
mu_s = linspace(2.04,2.06,num_m)
vv = zeros(num_m)
for k in 1:num_m
    mu = mu_s[k];
    A = rand(Poisson(mu),N,N);
    T = zeros(A);
    stoch_stabilize!(A, T)
    vv[k] = sum(T)/N^2
end
plot(mu_s,vv)

####

N = 1000; 
A = 4*ones(N,N);
T = zeros(A)
for k in 1:(N^2)
    parallel_topple_torus!(A,T)
end

#compare to a Poisson
P = rand(Poisson(4),N,N)

close("all")
figure()
plt[:hist](P[:])
plt[:hist](A[:])






