function stabilize_stoch_div_mat!(A, coin_flips)
	T = fill(0.0,size(A)); 
	A[:,2:end] .= 1;
	for t in 1:(size(A,2)-1)
		for x in 2:(size(A,1)-1) 
			z = max(A[x,t] -1,0)
			T[x,t] = z
			A[x,t] = A[x,t]-z; 
			for i in 1:2
				if(coin_flips[x,t,i] < 1/2)
					A[x+1,t+1] += z/2; 
				else
					A[x-1,t+1] += z/2;
				end
			end
		end
	end
	return T;
end

function compute_laplace(T)
	G = fill(0.0,length(T));
	for x in 2:(length(A)-1) 
		G[x] = -T[x] + T[x+1]/2 + T[x-1]/2; 
	end
	return G; 
end

function stabilize_stoch_div_vec!(A, coin_flips)
	T = fill(0.0,length(A))
	C = fill(0.0, length(A)); 
	A_prev = fill(-1.0,length(A));
	t = 0;
	while(maximum(abs.(A-A_prev)) > 0.001)
		t+=1; 
		copyto!(A_prev,A) 
		for x in 2:(length(A)-1) 
			z = max(A_prev[x] -1,0)
			T[x] += z;
			A[x] += -z
			for i in 1:2
				if(coin_flips[x,t,i] < 1/2)
					A[x+1] += z/2; 
				else
					A[x-1] += z/2;
				end
			end
		end
		C = A - compute_laplace(T); 
	end
	return T, C
end

function stabilize_stoch_div_vec!(A)
	T = fill(0.0,length(A))
	C = fill(0.0, length(A)); 
	A_prev = fill(-1.0,length(A));
	t = 0;
	while(maximum(abs.(A-A_prev)) > 0.01)
		t+=1; 
		copyto!(A_prev,A) 
		for x in 2:(length(A)-1) 
			#z = max(A_prev[x] -1,0)
			z = A_prev[x] - 1; 
			T[x] += z;
			A[x] += -z
			for i in 1:2
				if(rand() < 1/2)
					A[x+1] += z/2; 
				else
					A[x-1] += z/2;
				end
			end
		end
		C = A - compute_laplace(T); 
	end
	return T, C
end


N = 100; 
#coin_flips = rand(N,N^2,2); 
A = fill(2.0, N); 
@time T,C = stabilize_stoch_div_vec!(A);
A = A[2:end-1]; T = T[2:end-1]; C = C[2:end-1];


# using FileIO,Colors, IndirectArrays, DelimitedFiles
# c0 = colorant"white"
# c1 = colorant"blue"
# c_p = [c0, c1]
# Z = 1 .+ (A.==1);

# A_c = IndirectArray(Z, c_p);
# save("1_1_stoch_div_$(N).png", A_c); 


# N = 10; 
# M = div(N,2);
# #A = fill(0.0,N,2*N); A[M,1] = N^2/4;
# coin_flips = rand(N,N,2); 
# A = fill(2.0, N, N); 
# @time T_mat = stabilize_stoch_div_mat!(fill(2.0,N,N), coin_flips)
# @time T_vec = stabilize_stoch_div_vec!(fill(2.0,N), coin_flips)

# TT = sum(T_mat, dims = 2)