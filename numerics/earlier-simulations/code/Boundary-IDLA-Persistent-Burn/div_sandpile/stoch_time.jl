function compute_laplace(T)
	G = fill(0.0,length(T)); T[1] = T[end] = 0; 
	for x in 2:(length(G)-1) 
		G[x] = -T[x] + T[x+1]/2 + T[x-1]/2; 
	end
	return G; 
end


## compute increment with a new coin flip
function compute_diff_flip(Z, t)
	G = fill(0.0, length(Z));
	Z[1] = Z[end] = 0; #0 boundary conditions
	## update sandpile
	for x in 2:(length(G) -1)
		G[x] += - Z[x]; 
		for i in 1:2
			if(rand() < 1/2)
				G[x+1] += Z[x]/2; 
			else
				G[x-1] += Z[x]/2;
			end
		end
	end
	return G; 

end




N = 100; 
M = N; 
C = fill(0.0, N); 
T = fill(0.0, N); 
As = fill(2.0, M, N); 
Ts = fill(0.0, M, N); 
Cs = fill(0.0, M, N); 
As[:, 1] .= As[:,end] .= NaN; 



for t in 2:M
	Z = max.(As[t-1,:] .- 1 , 0); Z[end] = Z[1] = 0; 
	G = compute_diff_flip(Z, t); G[end] = G[1] = 0; 
	As[t,:] .= As[t-1,:] + G; 
	Ts[t,:] .= Ts[t-1,:] + Z; 	
	Cs[t,:] .= Cs[t-1,:] + (G - compute_laplace(Z)); 
end


As_ = fill(2.0, M, N); 
Ts_ = fill(0.0, M, N); 
for t in 2:M
	Z = max.(As_[t-1,:] .- 1 , 0); Z[end] = Z[1] = 0; 
	G = compute_laplace(Z); G[end] = G[1] = 0; 
	As_[t,:] .= As_[t-1,:] + G
	Ts_[t,:] .= Ts_[t-1,:] + Z; 
end

println(maximum(abs.(Ts-Ts_)))
heatmap(As.>4)