using GLMakie
N = 1000; 
K = 1000;
A = fill(2,N,K+1);
T = fill(0, N, K);

for y in 1:K 
	for x in 1:N
		z = div(A[x,y],2);
		A[x,y] = A[x,y] - 2*z; 
		T[x,y] += z; 
		for i in 1:2
			if(rand() < 1/2)
				if(x < N) A[x+1, y+1] += z; end
			else
				if(x > 1) A[x-1,y+1] += z; end 
			end
		end
	end
end
A = A[:,1:K];

heatmap(A)