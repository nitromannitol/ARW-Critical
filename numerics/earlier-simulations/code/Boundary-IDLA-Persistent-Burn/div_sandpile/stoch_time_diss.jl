using Plots, LinearAlgebra
function compute_rand_laplace(S, U = false)
	G = fill(0.0, length(S));
	if(U == false) U = rand(length(S)); end 
	for i in 2:(length(S)-1)
		G[i] -= S[i];
		if(U[i] < 1/4)
			G[i+1] += S[i]
		elseif(U[i] < 3/4)
			G[i+1] += S[i]/2;
			G[i-1] += S[i]/2; 
		elseif(U[i] < 1)
			G[i-1] += S[i]; 
		end
	end
	G[1] = G[end] = 0; 
	return G; 
end

function run_step!(A)
	G = compute_rand_laplace(A .- 1); 
	A .+= G; 
end


# num_iters = 1000; 
# max_t_vec = fill(0.0, num_iters); 
# N = 100; 
# for i in 1:num_iters
# 	max_t_vec[i] = stabilize(N); 
# end



error_vec = []
N = 100; M = N^2; 
A1 = fill(2.0, N);
A2 = fill(2.0, N); 
A1[end] = A1[1] = A2[end] = A2[1] = 0; 

T1 = fill(0.0, N); 
T2 = fill(0.0,N); 


## run one step
#for i in 1:100 run_step!(A1); end


for t in 2:M
	U = rand(N);

	Z1 = A1 .- 1; 
	Z2 = A2 .- 1; 
	Z1[1] = Z1[end] = Z2[end] = Z2[1] = 0; 

	 G1 = compute_rand_laplace(Z1,U);
	 	U = rand(N);

	 G2 = compute_rand_laplace(Z2,U);

	 T1 = T1 .+ Z1;
	 T2 = T2 .+ Z2; 

	#G = G .+ compute_rand_laplace(G,U); 
	#push!(error_vec, norm(G,2))

	 A1 .+= G1; 
	 A2 .+= G2; 

	push!(error_vec, norm(T1-T2,2))
end

plot(error_vec[100:end], title = "L2 distance", xlabel = "time")
