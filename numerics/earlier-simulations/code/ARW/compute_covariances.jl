## compute pair correlations

function get_stationary_state(N, q)
	A = fill(Int32(1), N, N); A[1,:] .= A[end,:] .= A[:,1] .= A[:,end] .= 0;
	S1,T1 = stabilize_gpu!(cu(A), q);
	return S1, T1; 
end



function get_correlations(N, q, num_iters)
	total_particles = fill(0.0, N, N); 
	pair = fill(0.0, N, N); 
	M = div(N,2); 
	for i in 1:num_iters
		S,T = get_stationary_state(N, q)
		total_particles .+= S;

		for x in 2:(N-1), y in 2:(N-1)
			if(S[x,y] == 1 && S[M,M] == 1)
				pair[x,y]  += 1
			end
		end
	end

	total_particles = total_particles ./ num_iters; 
	pair = pair ./ num_iters; 
	cov = pair .- (total_particles[M,M].*total_particles);
	cov[1,:] .= cov[end,:] .= cov[:,1] .= cov[:,end] .= NaN;


	return total_particles, pair, cov
end

N = 2^7; num_iters = 20
total_particles, pair, cov = get_correlations(N, 1/3f0, num_iters);
heatmap(total_particles, title = "Marginals")
heatmap(cov, title = "Two-Point Function") 