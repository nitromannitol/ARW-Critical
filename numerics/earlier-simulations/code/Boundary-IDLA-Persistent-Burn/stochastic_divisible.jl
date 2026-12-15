function stabilize_stoch_div!(A)
	N = size(A,1);
	T = fill(0.0,N,N); 
	for i in 1:N^2
		for x in 2:(N-1), y in 2:(N-1)
			if(A[x,y] > 1)
				z = max(A[x,y]-1,0)
				A[x,y] = 1; 
				T[x,y] += z;
				for ii in 1:2
					if(rand() < 1/2)
						A[x+1,y]+=z/4
						A[x-1,y]+=z/4;
					else
						A[x,y+1]+=z/4;
						A[x,y-1]+=z/4;
					end
				end
			end
		end
	end
	return T
end
N = 200; 
M = div(N,2);
#A = fill(2.0, N, N); 
A = fill(0.0,N,N); A[M,M] = N^2/4;
@time T = stabilize_stoch_div!(A)


using FileIO,Colors, IndirectArrays, DelimitedFiles
c0 = colorant"white"
c1 = colorant"blue"
c_p = [c0, c1]
Z = 1 .+ (T.>0);

A_c = IndirectArray(Z, c_p);
save("stoch_div_$(N).png", A_c); 
