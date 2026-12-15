using CUDA, Plots
const num_threads = 2^10; 

function stochastic_topple_gpu!(S, S_prev, T,moves, p, q)

	N = size(S,1);
	#compute offset to beginnign of block
	#and increment by thread ID
	index_x = (blockIdx().x-1)*blockDim().x + threadIdx().x
	stride_x = blockDim().x*gridDim().x;


	for x in index_x:stride_x:N
		if(x == 1 || x == N) continue; end ## zero boundary data
		if(S_prev[x] >= 2) T[x] += 1; S[x] -= 2; end


		if(S_prev[x-1] >= 2)
			if(moves[x-1] < p) #normal topple
				S[x] +=1; 
			elseif(moves[x-1] < q)
				S[x] +=2;
				#otherwise the mass goes all to the left
			end
		end
		if(S_prev[x+1] >= 2)
			if(moves[x+1] < p) #normal topple
				S[x] +=1; 
			elseif(moves[x+1] > q)
				S[x] +=2;  #otherwise all mass goes to the right
			end
		end

	end
	return nothing
end






function stabilize_gpu_1D!(S,T, p)

	num_iters = 0; 
	N = size(S,1); 
	S_prev = CUDA.fill(-1, N); 

	num_blocks = ceil(Int, N/num_threads);

	q = p  + (1-p)/2; 

	while(true)
		copyto!(S_prev, S); 

		moves = CUDA.rand(N); ## sample uniform randoms at each point 

		#topple once
		@cuda threads = num_threads blocks = num_blocks stochastic_topple_gpu!(S, S_prev, T,moves, p, q)

		#fail-safe
		num_iters += 1; 
		if(num_iters%(10*N) == 0 && (sum(S.> 1) == 0)) break; end
		if(num_iters > N^3) break; end
	end
end

function stabilize_ss_gpu_1D!(S,p)
	T = CUDA.fill(Int32(0), size(S)); 
	S = cu(S); 
	stabilize_gpu_1D!(S,T, p)
	return Array(S), Array(T);
end

## compute the density of the middle 3rd
function compute_density(N, p)
	S = fill(Int32(2), N); S[end] = S[1] = 0; 
	S, T =  stabilize_ss_gpu_1D!(S,p);
	SS = S[div(N,3): div(2*N,3)];
	return sum(SS)/length(SS); 
end

## compute the density of the middle 3rd
function compute_ss_density(N, p)
	S = fill(Int32(0), N); S[end] = S[1] = 0; 
	S[div(N,2)] = N;
	S, T =  stabilize_ss_gpu_1D!(S,p);
	SS = S[div(N,3): div(2*N,3)];
	TT = T[div(N,3): div(2*N,3)];
	return sum(SS)/length(SS); 
end

num_p = 20; 
N = 2^13; ps = range(0, 1, length=num_p); 
dens_vec = fill(0.0, num_p); dens_vec[end] = 1.0;
dens_vec_ss = fill(0.0, num_p); dens_vec_ss[end] = 1.0;

for i in 2:num_p
	@time dens_vec[i] = compute_density(N, ps[i]); 
	@time dens_vec_ss[i] = compute_ss_density(N,ps[i]); 
end
plot(ps[2:end], dens_vec[2:end], xlabel = "p", ylabel = "density", title = "Density of final sandpile over p with N = $N", label = "Interval", dpi = 512)
plot!(ps[2:end], dens_vec_ss[2:end], label = "Single-Source", dpi = 512)
#savefig("Density_Plot_N=$N")
 