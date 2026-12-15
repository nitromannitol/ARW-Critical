@everywhere function compute_laplace(T)
	G = fill(0.0,length(T)); T[1] = T[end] = 0; 
	for x in 2:(length(G)-1) 
		G[x] = -T[x] + T[x+1]/2 + T[x-1]/2; 
	end
	return G; 
end


## compute increment with a new coin flip
@everywhere function compute_diff_flip(Z)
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
	G[1] = G[end] = 0; 
	return G; 

end

@everywhere function compute_error(N)
	A = fill(2.0,N); A[1] = A[end] = 0; 
	T = fill(0.0,N); 
	A_ = fill(2.0,N);A_[1] = A_[end] = 0; 
	T_ = fill(0.0,N); 
	max_diff = 0; 

	while(true)
		Z = A .- 1; 
		G = compute_diff_flip(Z, t); 
		A .= A + G; 
		T .= T + Z;  

		Z = A_ .- 1;  
		G = compute_laplace(Z); 
		A_ .= A_ + G;
		T_ .= T_ + Z; 

		max_diff = max(max_diff, maximum(abs.(T-T_)));

	

		if( (maximum(A_)-1 < 0.0001) && (maximum(A) - 1 < 0.0001)) break; end 
	end

	M = (N-1)/2; 
	TT = fill(0.0, N);
	for x in 1:N 
		xx = x + (M-N)
		TT[x] = (M)^2 - xx^2; 
	end
	#[T_ TT]
	T[1] = T[end] = 0; 

	return max_diff;


end



@everywhere function compute_error_l2(N)
	A = fill(2.0,N); A[1] = A[end] = 0; 
	T = fill(0.0,N); 

	while(true)
		Z = A .- 1; 
		G = compute_diff_flip(Z); 
		A .= A + G; 
		T .= T + Z;  


		if( (maximum(A) - 1 < 0.01)) break; end 
	end

	M = (N-1)/2; 
	TT = fill(0.0, N);
	for x in 1:N 
		xx = x + (M-N)
		TT[x] = (M)^2 - xx^2; 
	end
	T[1] = T[end] = 0; 

	return norm(T-TT,2)^2/N; 

end


Ns = 100:500:5000
K = length(Ns)

@time error_vec1 = pmap(compute_error_l2, Ns)

#error_vec =  SharedArray{Float64}(K)


#@time begin 
#@sync @distributed for i in 1:K
#	N = Ns[i]; 
#	error_vec[i] = compute_error_l2(N);
#	println(N)
#end
#end


#N = 200
#A,T,A_,T_ = compute_error(N);
#rintln(maximum(abs.(T-T_)))

