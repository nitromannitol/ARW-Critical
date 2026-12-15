### manna sandpile in 1D 
function topple1D(A)
	N = length(A);
	T = fill(0, N)
	A_prev = fill(-1,N);
	while(A != A_prev)
		copyto!(A_prev, A); 
		isTopple = false;
		for x in 1:N 
			if(A_prev[x] >= 2)
				z = A_prev[x]; 
				A[x] = A[x]-z; 
				isTopple = true
				T[x] += 1;
				for i in 1:z
					coin_flip = rand(); 
					if(coin_flip < 1/3)
						if(x > 1)
							A[x-1]+=1;
						end
					elseif(coin_flip < 2/3)
						if(x < N)
							A[x+1]+=1;
						end
					else
						A[x] +=1; 
					end
				end

			end
		end
		if(isTopple == false) break; end
	end
	return A,T
end


#start with 2 
N = 100000; 
M = div(N,2); 
A = fill(0, N); 
A[M] = div(N,4); 

@time A,T = topple1D(A)
lines(T); 

println(sum(A[T.>0])/sum(T.>0))
