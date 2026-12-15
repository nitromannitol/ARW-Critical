const num_threads = 2^10; 
using LinearAlgebra


## compute increment with a new coin flip
function update_flip_gpu!(L, R, Z)
	N = length(Z); 

	index_x = (blockIdx().x-1)*blockDim().x + threadIdx().x
	stride_x = blockDim().x*gridDim().x;
	for x in index_x:stride_x:N
		if(x == 1 || x == N) continue; end
		for i in 1:2
			if(rand() < 1/2)
				R[x+1] += Z[x]/2; 
			else
				L[x-1] += Z[x]/2;
			end
		end

	end
	return nothing; 
end

function update_mats!(L, R, A,Z, T)
	N = length(A); 
	A[1] = A[end] = 0; 

	index_x = (blockIdx().x-1)*blockDim().x + threadIdx().x
	stride_x = blockDim().x*gridDim().x;
	for x in index_x:stride_x:N
		L[x] = R[x] = 0; 
		Z[x] = A[x] - 1; 
		T[x] = T[x] + (A[x] - 1)
	end
	return nothing; 
end

function update_sand!(L,R,A, Z)
	N = length(A); 
	index_x = (blockIdx().x-1)*blockDim().x + threadIdx().x
	stride_x = blockDim().x*gridDim().x;
	for x in index_x:stride_x:N
		A[x] = A[x] - Z[x] + L[x] + R[x]; 
	end
	return nothing; 
end


function compute_error_gpu(N)
	#A = fill(2.0,N); A[1] = A[end] = 0; A = cu(A); 
	A = CUDA.fill(2.0,N);
	T = CUDA.fill(0.0,N);  
	Z = CUDA.fill(0.0,N); 

	L = CUDA.fill(0.0,N); 
	R = CUDA.fill(0.0,N); 

	#A_ = CUDA.fill(2.0,N);
	#T_ = CUDA.fill(2.0,N);
	#Z_ = CUDA.fill(0.0,N); 
	num_blocks = ceil(Int, N/num_threads)
	num_iters = 1; 

	while(true)
		@cuda threads = (num_threads) blocks = (num_blocks) update_flip_gpu!(L,R,Z);
		

		## do the command
		#A = A - Z + L + R; 
		@cuda threads = (num_threads) blocks = (num_blocks) update_sand!(L,R,A, Z);


		## do the commands
		## copyto!(Z, A .- 1); 
		## T = T +  Z; 
		@cuda threads = (num_threads) blocks = (num_blocks) update_mats!(L,R,A, Z, T);




		#if(num_iters == N^2) break; end
		num_iters +=1; 
		if(num_iters%(N) == 0 && maximum(A) - 1 < 0.001) break; end
		#num_iters +=1; 
	end



	M = (N-1)/2; 
	TT = fill(0.0, N);
	for x in 1:N 
		xx = x + (M-N)
		TT[x] = (M)^2 - xx^2; 
	end
	T = Array(T); T[1] = T[end] = 0; 

	#return maximum(abs.(T-TT)); 
	return norm(T-TT,2)^2/N; 

	#return Array(A), Array(T);
end


error_vec = Vector{Float64}(); 
#Ns = 100:200:2000
#Ns = 100:500:9600
#Ns = 10100:500:100000
Ns = 6000:1000:10000
for N in Ns
	println("$(N), $(@time push!(error_vec, compute_error_gpu(N)))")
end

#N = 2^11
#@time A,T = compute_error_gpu(N);
#T[1] = T[end] = 0; 
#lines(T)

#lines!(TT)



