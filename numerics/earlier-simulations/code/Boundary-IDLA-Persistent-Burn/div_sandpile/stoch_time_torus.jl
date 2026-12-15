using Plots, LinearAlgebra
function get_neighbor(i,N)
	if(i == 1) 
		return [N, 2]
	elseif(i == N)
		return [N-1, 1]
	else
		return [i-1, i+1]
	end
end

function compute_rand_laplace(S, U = false)
	G = fill(0.0, length(S));
	if(U == false) U = rand(length(S)); end
	for i in 1:length(S)
		G[i] -= S[i];
		neighbors = get_neighbor(i,N)
		if(U[i] < 1/4)
			G[neighbors[1]] += S[i]
		elseif(U[i] < 3/4)
			G[neighbors[1]] += S[i]/2;
			G[neighbors[2]] += S[i]/2; 
		elseif(U[i] < 1)
			G[neighbors[2]] += S[i]; 
		end
	end
	return G; 
end

function run_step(A)
G = compute_rand_laplace(A .- 1); 
A .+= G;  
end

# N = 100; 
# M = N^2; 
# A1 = fill(2.0, N); 
# A2 = fill(2.0, N); 
# T = fill(0.0, N); 
# max_ts = []; 

# #A1 = Float64.(rand(2:4,N)); 
# #A2 = Float64.(rand(2:4,N)); 

# ## run one step
# for i in 1:100 run_step(A1); end
# #A1 = rand(1:2, N); 
# #A1 = A1 .- (sum(A1)-sum(A2))/N


# G = rand(3:4, N); G = G .- sum(G)/length(G);


# error_vec = []


# for t in 2:M
# 	U = rand(N);


# 	 G1 = compute_rand_laplace(max.(A1 .- 1,0),U);
# 	 G2 = compute_rand_laplace(max.(A2 .- 1,0),U);

# 	#G = G .+ compute_rand_laplace(G,U); 
# 	#push!(error_vec, norm(G,2))

# 	 A1 .+= G1; 
# 	 A2 .+= G2; 

# 	push!(error_vec, norm(A1-A2,2))
# end

# plot(error_vec[100:end], title = "L2 distance", xlabel = "time")


### different thing to estimate

N = 100; 
M = N^2; 

G = compute_rand_laplace(ones(N));
error_vec = []
#U = fill(0.5, N); 

for t in 2:M
	G .= (G .+ compute_rand_laplace(G)); 
	push!(error_vec, norm(G,2))
end

plot(error_vec[100:end], title = "L2 distance", xlabel = "time")