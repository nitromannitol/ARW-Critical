function stoch_stabilize!(A, T)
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


function stoch_stabilize_lazy!(A, T)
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
            		if(x > 1) A[x - 1, y] +=1 ; end
			    elseif(coin_flip < 2/5) 
			    	if(x < N) A[x + 1, y] +=1; end
			    elseif(coin_flip < 3/5) 
			    	if(y > 1) A[x, y-1] += 1; end; 
			    elseif(coin_flip<4/5)
			    	if(y < N) A[x, y+1] +=1; end; 
			    elseif(coin_flip<1)
			    	A[x,y]+=1;
			    end
			end
		end
        row, col = findn(A.>3);
        if(length(row) == 0) break; end; 
    end
end



function averageOverBoxes(K, b)
    m,n = size(K); 
    mm = Int(floor(m/b)); 
    nn = Int(floor(n/b));
    KK = zeros(mm,nn); 
    for i in 1:mm
        for j in 1:nn 
            KK[i,j] = mean(K[(i-1)*b+1:i*b,(j-1)*b+1:j*b])
        end
    end
    return KK
end


function stoch_stabilize_perturb!(A, T,epsilon = 0.1)
    row, col = findn(A.>3);
    N = size(A,1)
    while(true)
        for i in 1:length(row)
        	x = row[i]; y = col[i]; 
        	A[x,y]-=4;
        	T[x,y]+=1;
        	coin_flip = rand()
        	if(coin_flip < epsilon)
	        	for kk in 1:4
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
			else
	    		if(x > 1) A[x - 1, y] +=1 ; end
		    	if(x < N) A[x + 1, y] +=1; end
		    	if(y > 1) A[x, y-1] += 1; end; 
		    	if(y < N) A[x, y+1] +=1; end; 
		    end			
		end
        row, col = findn(A.>3);
        if(length(row) == 0) break; end; 
    end
end






num_N = 50; 
N_s = linspace(50,500,num_N)
N_s = Int.(round.(N_s))

zz = zeros(num_N)
for k in 1:num_N
	N = N_s[k];
	A = 2*ones(N,N)
	for i in 1:N 
		for j in 1:N 
			if((i+j)%20==0)
				A[i,j] = 4
			end
		end
	end
	m_before = mean(A); 


	T = zeros(A)
	@time stoch_stabilize!(A, T)
	m_after = mean(A); 
	println(m_before, " ", m_after)
	zz[k] = m_after

end





num_N = 100; 
N_s = linspace(100,1000,num_N)
N_s = Int.(round.(N_s))

zz = zeros(num_N)
for k in 1:num_N
	N = N_s[k];
	A = 4*ones(N,N)
	T = zeros(A)
	stoch_stabilize!(A, T)
	println(mean(A))
end







N = 2000; 
A = zeros(N,N);
T = zeros(A);
center = Int(round(N/2));
A[center,center]+=Int(round(N^2/2));
stoch_stabilize!(A, T)
mean(A[T.>0])

### add a grain of sand to the center


N = 1000; 
A = zeros(N,N);
T = zeros(A);
center = Int(round(N/2));
A[center,center]+=Int(round(N^2/2));
stoch_stabilize_lazy!(A, T)
mean(A[T.>0])



#####
N = 500; 
center = Int(round(N/2))
A = 3*ones(N,N)
T = zeros(A)
A[center,center]+=1;
A2 = deepcopy(A); 
stoch_stabilize!(A, T)

T2 = zeros(A2)

stoch_stabilize_perturb!(A2,T2,0)


T_1 = zeros(A)
T2_1 = zeros(A2)

A[center,center]+=10;
A2[center,center]+=10;

stoch_stabilize!(A, T_1)
stoch_stabilize_perturb!(A2,T2_1,0)


####

#add a small bernoulli background to center 
N = 2000; 
rand_field = rand(Bernoulli(0.0001),N,N)
A = 3*ones(N,N);
T = zeros(A);
A = A + rand_field
A2 = deepcopy(A); 
T2 = zeros(A2)
#@time stoch_stabilize!(A, T)
#mean(A)
@time stoch_stabilize_perturb!(A2,T2,0)
mean(A2)


####








