### manna sandpile in 1D 
function topple2D(A)
	N = size(A,1);
	T = fill(0, size(A))
	A_prev = fill(-1,size(A));
	while(A != A_prev)
		copyto!(A_prev, A); 
		isTopple = false;
		for x in 1:N, y in 1:N
			if(A_prev[x,y] >= 2)
				z = A_prev[x,y]; 
				A[x,y] = A[x,y]-z; 
				isTopple = true
				T[x,y] += 1;
				for i in 1:z
					coin_flip = rand(); 
					if(coin_flip < 1/4)
						if(x > 1)
							A[x-1,y]+=1;
						end
					elseif(coin_flip < 1/2)
						if(x < N)
							A[x+1,y]+=1;
						end
					elseif(coin_flip < 3/4)
						if(y > 1)
							A[x,y-1]+=1;
						end					
					else
						if(y < N)
							A[x,y+1]+=1;
						end
					end
				end

			end
		end
		if(isTopple == false) break; end
	end
	return A,T
end


#start with 2 
N = 2000; 
M = div(N,2); 
A = fill(0,N, N); 
A[M,M] = div(N,2)^2; 

@time A,T = topple2D(A)
heatmap(1 .- A, colormap = :grays)



using FileIO,Colors, IndirectArrays, DelimitedFiles
c0 = colorant"white"
c1 = colorant"black"
c_p = [c0, c1]
Z = A .+ 1; 

A_c = IndirectArray(Z, c_p);
save("manna_$(N).png", A_c); 
