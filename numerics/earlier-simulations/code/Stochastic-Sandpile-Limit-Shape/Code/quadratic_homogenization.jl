#do quadratics homogenize?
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


function q_M(M, x)
	return 1/2*(x'*M*x); 
end


function stochastic_add!(A,x,y,val)
	N,M = size(A);
	A[x,y]-=4*val;
	for kk in 1:(4*val)
		zz = rand(1:4)
		if(zz == 1) 
    		if(x > 1) A[x - 1, y] +=1; end; 
	    elseif(zz==2)
	    	if(x < N ) A[x + 1, y] +=1;  end; 
	    elseif(zz==3)
	    	if(y > 1) A[x, y-1] += 1;  end; 
	    elseif(zz==4)
	    	if(y < N ) A[x, y+1] +=1;  end; 
	    end
	end
end

function det_add!(A,x,y,val)
	N,M = size(A);
	A[x,y]-=4*val;
	if(x > 1) A[x - 1, y] +=val ; end
	if(x < N) A[x + 1, y] +=val; end
	if(y > 1) A[x, y-1] += val; end; 
	if(y < M) A[x, y+1] +=val; end; 
end





N = 100
A = zeros(N,N)
a = 1; b = 1; c = 2;
M = 1/2*[c-a b; b c+a]
center = Int(round(N/2));


A_det = zeros(A); 
A_rand = zeros(A);
T = zeros(N+2,N+2)
for x in 1:(N+2) 
	for y in 1:(N+2)
		T[x,y] = ceil(q_M(M, [x-center;y-center])[1] )
		#T[x,y]=100
		#T[x,y] = q_M(M, [x-center; y-center])[1] 
	end
end
T = T + minimum(T) 



if(false)
for x in 1:N
	for y in 1:N
		zz = T[x,y]
		det_add!(A_det,x,y,zz)
		stochastic_add!(A_rand,x,y,zz)
	end
end

A_det = A_det[2:N-1,2:N-1]
A_rand = A_rand[2:N-1,2:N-1]


mean(A_det)
mean(A_rand)

end

function st_emit(T,x,y)
	zz = 0;
	for k in 1:(4*T[x,y])
		if(rand() < 1/4)
			zz = zz-1
		end
	end
	return zz; 
end

function st_recieve(T,x,y)
	zz = 0 
	for k in 1:(4*T[x,y])
		if(rand() < 1/4)
			zz = zz + 1
		end
	end
	return zz
end



if(false)
function st_emit(T,x,y)
	return -T[x,y];
end

function st_recieve(T,x,y)
	return T[x,y]
end
end



num_samples = 100
val_vec = zeros(num_samples)


num_N = 100
N_s = linspace(10,1000,num_N)
N_s = Int.(round.(N_s));

for k in 1:num_samples
	N = N_s[k]

	
	T = zeros(N+2,N+2)
	for x in 1:(N+2) 
		for y in 1:(N+2)
			T[x,y] = ceil(q_M(M, [x-center;y-center])[1] )
			#T[x,y]=100
			#T[x,y] = q_M(M, [x-center; y-center])[1] 
		end
	end
	T = T + minimum(T) 



	##comparison 
	val = 0 
	for i in 2:(N+1) 

		x = i; y = 2; 
		val = val + st_emit(T,x,y)
		val = val + st_recieve(T,x,y-1)



		x = i; y = N+1; 
		val = val + st_emit(T,x,y)
		val = val + st_recieve(T,x,y+1)



		
		x = 2; y = i; 
		val = val + st_emit(T,x,y)
		val = val + st_recieve(T,x-1,y)

		
		x = N+1; y = i; 
		val = val + st_emit(T,x,y)
		val = val + st_recieve(T,x+1,y)


	end
	println(val/N^2)
	val_vec[k] = val

end


function buildBackground(M,N)
	center = Int(round(N/2));
	A_det = zeros(N,N); 
	A_rand = zeros(N,N);
	T = zeros(N+2,N+2)
	for x in 1:(N+2) 
		for y in 1:(N+2)
			T[x,y] = ceil(q_M(M, [x-center;y-center])[1] )
		end
	end
	T = T + minimum(T) 



	for x in 1:N
		for y in 1:N
			zz = T[x,y]
			det_add!(A_det,x,y,zz)
			stochastic_add!(A_rand,x,y,zz)
		end
	end
	A_det = A_det[2:N-1,2:N-1]; 
	A_rand = A_rand[2:N-1,2:N-1];

	return A_det, A_rand; 

end




#####
#construct gamma set for stochastic sandpile

N = 100; 
num_b = 20; 
num_a = 20; 
num_c = 100; 
a_s = linspace(0,4,num_a)
b_s = linspace(0,4,num_b)
c_s = linspace(2.0,2.1,num_c)
fig_mat = zeros(num_a, num_b)


for k in 1:num_a
	for kk in 1:num_b
		a = a_s[k]; b = b_s[kk];
		c_max = 2; 
		for i in 1:num_c
			c = c_s[i]
			M = 1/2*[c-a b; b c+a]
			eta_det, eta_rand = buildBackground(M,N)
			T = zeros(eta_rand)
			stoch_stabilize_torus!(eta_rand, T)
			if(all(T.>=1)) break; end; 
			c_max = c; 
		end
		fig_mat[k,kk] = c_max; 
			println(c_max)
	end
end



##test
N = 500
a = 0; b = 0; 
c_max = 2; 
for i in 1:num_c
	c = c_s[i]
	M = 1/2*[c-a b; b c+a]
	eta_det, eta_rand = buildBackground(M,N)
	T = zeros(eta_rand)
	#stoch_stabilize_torus!(eta_det, T)
	stoch_stabilize_torus!(eta_rand, T)
	if(all(T.>=1)) break; end; 
	c_max = c; 
	println(c_max)
end






##test
N = 1000
num_mu = 100; 
mu_s = linspace(2.04,2.06,num_mu)
mu_max = 2; 
zz = zeros(num_mu)
zz2 = zeros(num_mu)
zz3 = zeros(num_mu)
for i in 1:num_mu
	mu = mu_s[i]; 
	eta_rand = rand(Poisson(mu),N,N)
	T = zeros(eta_rand)
	stoch_stabilize_torus!(eta_rand, T)
	#if(all(T.>=1)) break; end; 
	mu_max = mu; 
	println(mu_max)
	zz[i] = sum(T); 
	zz2[i] = sum(T.>=1);
	zz3[i] = mean(eta_rand)
	println(zz2[i])
end




##test
N = 500
num_mu = 100; 
mu_s = linspace(2.04,2.06,num_mu)
mu_max = 2; 
zz = zeros(num_mu)
zz2 = zeros(num_mu)
zz3 = zeros(num_mu)
for i in 1:num_mu
	mu = mu_s[i]; 
	eta_rand = rand(Poisson(mu),N,N)
	T = zeros(eta_rand)
	stoch_stabilize!(eta_rand, T)
	#if(all(T.>=1)) break; end; 
	#mu_max = mu; 
	#println(mu_max)
	zz[i] = sum(T); 
	zz2[i] = sum(T.>=1);
	zz3[i] = mean(eta_rand)
	println(mu, " ", zz3[i])
end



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


num_samples = 10000; 
N = 1000; 
A_s = zeros(N,N);

m0 = 0; 
m1 = 0; 
m2 = 0; 
m3 = 0; 


z = 0; 
z_vec = zeros(num_samples);

for k in 1:num_samples
	A = 5*ones(N,N)
	T = zeros(A); 
	stoch_stabilize!(A, T)
	m0+=sum(A.==0)./length(A);
	m1+=sum(A.==1)./length(A);
	m2+=sum(A.==2)./length(A);
	m3+=sum(A.==3)./length(A);
	z_vec[k] = mean(A); 
	z = z + mean(A); 
	println([m0./k m1./k m2./k m3./k])
	println(z./k)
end
m0 = m0./num_samples; m1 = m1./num_samples; m2 = m2./num_samples; m3 = m3./num_samples; 
z = z./num_samples;
[m0 m1 m2 m3]
println(z)

[sum(A.==0)./length(A), sum(A.==1)./length(A), sum(A.==2)./length(A), sum(A.==3)./length(A)]
