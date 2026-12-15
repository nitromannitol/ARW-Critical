### manna sandpile in 1D 
function topple1D(A)
	N = length(A);
	T = fill(0, N)
	A_prev = fill(-1,N);
	F = fill(0.0, N); 
	while(A != A_prev)
		copyto!(A_prev, A); 
		isTopple = false;
		for x in 1:N 
			if(A_prev[x] >= 2)
				z = A_prev[x]; 
				A[x] = A[x]-z; 
				isTopple = true
				T[x] += 1;
				delta_fp = -1/2;
				delta_fm = -1/2; 
				for i in 1:z
					coin_flip = rand(); 
					if(coin_flip < 1/2)
						if(x > 1)
							A[x-1]+=1;
							delta_fm += 1;
						end
					else
						if(x < N)
							A[x+1]+=1;
							delta_fp += 1; 
						end
					end
				end


				if(x > 1)
					F[x-1] = F[x-1] + delta_fm; 
				end
				if(x < N)
					F[x+1] = F[x+1] + delta_fp; 
				end

			end
		end
		if(isTopple == false) break; end
	end
	return A,T,F
end

function compute_laplace(T)
	N = length(T);
	G = fill(0, N)
	
	for x in 2:(N-1)
		G[x] = -2*T[x] + T[x-1] + T[x+1]
	end
	G[1] = -2*T[1] + T[2];
	G[end] = -2*T[end] + T[end-1];
	return G;
end



#start with 2 
N = 10; 
M = div(N,2); 
A = fill(2, N); 
#A[M] = div(N,4); 

@time A,T,F = topple1D(A)
lines(T); 

println(sum(A[T.>0])/sum(T.>0))
G = compute_laplace(T)+F; 