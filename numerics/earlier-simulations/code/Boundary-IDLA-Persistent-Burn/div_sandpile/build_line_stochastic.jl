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

N = 5000
A = fill(1.0, N); A[1] = A[end] = 0; 
A[div(N,2)] = 2.0; 
T = fill(0.0,N); 

while(maximum(A) > 1.01)
	Z = (A .- 1); Z[1] = Z[end] = 0; 
	G = compute_rand_laplace(Z); 
	A .+= G; 
	T .+= Z; 
end
