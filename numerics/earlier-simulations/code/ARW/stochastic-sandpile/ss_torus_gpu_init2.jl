using CUDA 
const num_threads = 2^10; 

function pull_from_neighbors!(S_prev, moves, x, q, N)
	
	L = x-1; if(L == 0); L = N; end 
	R = x+1; if(R == N+1); R = 1; end


	z = 0; 
	if(moves[L] < q)
		z = z + (S_prev[L]>1); 
	elseif(moves[L] < q + (1-q)/2)
		z = z + 2*(S_prev[L] > 1); 
	end

	if(moves[R] < q)
		z = z + (S_prev[R] > 1); 
	elseif(moves[R] > q + (1-q)/2)
		z = z + 2*(S_prev[R] > 1); 
	end

	return z - 2*(S_prev[x] > 1); 


end

function one_step_parallel_topple!(S, S_prev, moves, q)
	N = length(S);
	#compute offset to beginnign of block
	#and increment by thread ID
	index_x = (blockIdx().x-1)*blockDim().x + threadIdx().x
	stride_x = blockDim().x*gridDim().x;


	for x in index_x:stride_x:N
		S[x] = S[x] + pull_from_neighbors!(S_prev, moves, x, q, N) 
	end



	return nothing; 


end



function stabilize_gpu_1D(S, q)

	num_iters = 0; 
	N = length(S); 
	num_blocks = ceil(Int, N/num_threads);
	S_prev = CUDA.fill(0, N); 
	z = 0; 
	while(true)
		copyto!(S_prev, S); 
		zz =  sum(S_prev.>1); 
		z = z +zz
		moves = CUDA.rand(N); 
		@cuda threads = num_threads blocks = num_blocks  one_step_parallel_topple!(S, S_prev, moves, q)
		if(zz == 0) break; end

		#fail-safe
		num_iters += 1; 
		if(num_iters > N^5) break; end
	end
	return S
end


function get_dens(N, q)
	M = div(N,2); 
	S = fill(0, N); S[M] = M; 
	@time S = stabilize_gpu_1D(cu(S), q);
	M1 = floor(Int, M/3); M2 = ceil(Int, 2*M/3); 

	return sum(S[M1:M2])/length(S[M1:M2]);
end

# N = 2^11; M = div(N,2); 
# S = fill(0, N); 
# S[M] = M; 
# q = 1/2;
# @time S,T = stabilize_gpu_1D(cu(S), q);




N = 2^8;
num_q = 20; 
qs = range(0, 1, length=num_q)
q_dens = fill(0.0, num_q); 
for i in 2:num_q
	q_dens[i] = get_dens(N, qs[i])
end

q_gpu = q_dens[2:end]; 

plot(qs[2:end], q_cpu, label = "cpu")
#plot!(qs[2:end], q_gpu, label = "gpu");



#println(sum(S[T.>0])/sum(T.>0))