
## compute increment with a new coin flip
function update_flip_gpu_even!(Z, S)
	N = length(Z); 

	index_x = (blockIdx().x-1)*blockDim().x + threadIdx().x
	stride_x = blockDim().x*gridDim().x;
	for x in index_x:stride_x:N
	#	if(x == 1 || x == N || x%2 == 1) continue; end
		for i in 1:2
			if(rand() < 1/2)
				S[x+1] += Z[x]/2; 
			else
				S[x-1] += Z[x]/2;
			end
		end

	end
	return nothing; 
end

## compute increment with a new coin flip
function update_flip_gpu_odd!(Z, S)
	N = length(Z); 

	index_x = (blockIdx().x-1)*blockDim().x + threadIdx().x
	stride_x = blockDim().x*gridDim().x;
	for x in index_x:stride_x:N
		#if(x == 1 || x == N || x%2 == 0) continue; end
		for i in 1:2
			if(rand() < 1/2)
				S[x+1] += Z[x]/2; 
			else
				S[x-1] += Z[x]/2;
			end
		end

	end
	return nothing; 
end



function compute_error_gpu_faster(N)
	S = CUDA.fill(2.0f0,N);
	T = CUDA.fill(0.0f0,N);  
	Z = CUDA.fill(0.0f0,N); 

	num_blocks = ceil(Int, N/num_threads)
	num_iters = 1; 
	while(true)
		Z .= (S.-1); 
		T .+= Z; 
		S .-= Z;


		@cuda threads = (num_threads) blocks = (num_blocks) update_flip_gpu_even!(Z, S);
		@cuda threads = (num_threads) blocks = (num_blocks) update_flip_gpu_odd!(Z, S);


		if(num_iters == N^2) break; end
		num_iters+=1;
		#if(num_iters%(N) == 0 && maximum(S) - 1 < 0.001) break; end
	end



	M = (N-1)/2; 
	TT = fill(0.0, N);
	for x in 1:N 
		xx = x + (M-N)
		TT[x] = (M)^2 - xx^2; 
	end
	T = Array(T); T[1] = T[end] = 0; 

	#return maximum(abs.(T-TT)); 
	#return norm(T-TT,2)^2/N; 

	return Array(S), Array(T);
end

N = 500;
@time S,T = compute_error_gpu_faster(N);
@time A, TT = compute_error_gpu(N);