## compute increment with a new coin flip
function update_flip_cpu!(A, Z)
	N = length(Z); 
	A[1] = A[N] = 0; 
	for x in 2:(N-1)
		A[x] = A[x] - Z[x]; 
		for i in 1:2
			if(rand() < 1/2)
				A[x+1] += Z[x]/2; 
			else
				A[x-1] += Z[x]/2;
			end
		end
	end
end


function compute_error_cpu(N)
	A = fill(2.0,N);
	T = fill(0.0,N);  
	Z = fill(0.0,N); 
	while(true)


		copyto!(Z, A .- 1); 
		T = T +  Z; 
		update_flip_cpu!(A, Z); 

		if(maximum(A) - 1 < 0.01) break; end
	end

	return Array(A), Array(T);

end


N = 2^11
@time A,T = compute_error_cpu(N);
T[1] = T[end] = 0; 
lines(T)

