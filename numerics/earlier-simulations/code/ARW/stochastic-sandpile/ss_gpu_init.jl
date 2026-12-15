using CUDA 
const num_threads = 2^10; 

function pull_from_neighbors!(T_curr, moves, x, q, N)
	
	L = x-1;
	R = x + 1; 


	z = 0; 
	if(moves[L] < q)
		z = z + T_curr[L]; 
	elseif(moves[L] < q + (1-q)/2)
		z = z + 2*T_curr[L]; 
	end

	if(moves[R] < q)
		z = z + T_curr[R]; 
	elseif(moves[R] > q + (1-q)/2)
		z = z + 2*T_curr[R]; 
	end
	return z;


end

function one_step_parallel_topple!(S, T_curr, moves, q)
	N = length(S);
	#compute offset to beginnign of block
	#and increment by thread ID
	index_x = (blockIdx().x-1)*blockDim().x + threadIdx().x
	stride_x = blockDim().x*gridDim().x;


	for x in index_x:stride_x:N
		if(x == 1 || x == N) continue; end
		S[x] = S[x] -2*T_curr[x] + pull_from_neighbors!(T_curr, moves, x, q, N) 
	end



	return nothing; 


end



function stabilize_gpu_1D!(S, T, q)

	num_iters = 0; 
	N = length(S); 
	num_blocks = ceil(Int, N/num_threads);
	T_curr = CUDA.fill(1, N); 
	S[1] = S[end] = 0; 

	while(sum(T_curr) > 0)
		copyto!(T_curr, S.>2);  
		T .+= T_curr; 

		moves = CUDA.rand(N); 
		@cuda threads = num_threads blocks = num_blocks  one_step_parallel_topple!(S, T_curr, moves, q)

		#fail-safe
		num_iters += 1; 
		if(num_iters > N^5) break; end
	end
end


function stabilize_gpu_1D(S, q)
	N = length(S); 
	T = CUDA.fill(0 , N); 
	stabilize_gpu_1D!(S, T, q)
	return Array(S), Array(T); 
end

N = 2^5; M = div(N,2); 
S = fill(0, N); 
S[M] = M; 
q = 1/2;
S,T = stabilize_gpu_1D(cu(S), q)