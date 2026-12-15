function compute_laplace(T)
	G = fill(0.0,length(T));
	for x in 2:(length(A)-1) 
		G[x] = -T[x] + T[x+1]/2 + T[x-1]/2; 
	end
	return G; 
end

## compute the increment 
function compute_diff_flip(Z, t, coin_flips)
	G = fill(0.0, length(Z));

	## update sandpile
	for x in 2:(length(G) -1)
		G[x] += - Z[x]; 
		for i in 1:2
			if(coin_flips[x,t,i] < 1/2)
				G[x+1] += Z[x]/2; 
			else
				G[x-1] += Z[x]/2;
			end
		end
	end
	return G; 

end

## compute increment with a new coin flip
function compute_diff_flip(Z, t)
	G = fill(0.0, length(Z));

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

# function stabilize_stoch_div_vec!(A, coin_flips)
# 	T = fill(0.0,length(A))

# 	for t in 1:length(A)
# 		Z = max.(A .- 1 , 0); Z[end] = Z[1] = 0; 
# 		T .= T + Z; 
# 		A .= A + compute_diff_flip(Z, t, coin_flips); 
# 	end
# 	C = A - compute_laplace(T); 
# 	return T, C
# end


# function stabilize_error!(A, coin_flips)
# 	C = fill(0.0, length(A)); 
# 	C_vec = fill(0.0,length(A)); 
# 	for t in 1:length(A)
# 		Z = max.(A .- 1 , 0); Z[end] = Z[1] = 0; 
# 		G = compute_diff_flip(Z, t, coin_flips);  G[end] = G[1] = 0; 
# 		C .= C + (G - compute_laplace(Z)); 
# 		A .= A + G; 
# 		C_vec[t] = C[2]; 
# 	end
# 	return C, C_vec
# end


function stabilize_error!(A)
	C = fill(0.0, length(A)); 
	C_vec = [];
	M = div(length(A),2)
	while(true)
		Z = max.(A .- 1 , 0); Z[end] = Z[1] = 0; 
		G = compute_diff_flip(Z, t); G[end] = G[1] = 0; 
		C .= C + (G - compute_laplace(Z)); 
		A .= A + G; 
		push!(C_vec, sum(C[2:end-1]))
		#push!(C_vec,  maximum(C))
		if(maximum(Z) < 0.01) break; end
	end
	return C, Float64.(C_vec)
end

# Ns = 10:10:200
# ZZ = Vector{Float64}()
# for N in Ns
# 	A = fill(2.0, N); A[1] = A[end] = 0; 
# 	@time C,C_vec = stabilize_error!(A)
# 	push!(ZZ, C_vec[end])
# end





N = 500; 
A = fill(2.0, N); A[1] = A[end] = 0; 
max_A = 0; 
for i in 1:N
	Z = max.(A .- 1 , 0); Z[end] = Z[1] = 0; 
	G = compute_diff_flip(Z, t); G[end] = G[1] = 0; 
	A .= A + G; A[1]=A[end] = 0; 
	max_A = max(max_A, maximum(A));
end

# @time C,C_vec = stabilize_error!(A)
# plot(C_vec)
# C = C[2:end-1]

# N = 100; 
# coin_flips = rand(N,N^2,2); 
# A = fill(2.0, N); 
# @time C,C_vec = stabilize_error!(A, coin_flips)

# AA = fill(2.0, N); 
# @time T,CC = stabilize_stoch_div_vec!(AA, coin_flips)
