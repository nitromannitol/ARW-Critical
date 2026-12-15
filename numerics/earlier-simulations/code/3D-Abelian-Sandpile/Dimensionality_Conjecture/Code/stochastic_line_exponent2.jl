#close("all")
function stochastic_stabilize!(A,T)
	N = size(A,1); 
	while(true)
		rows = findn(A.>=2);
		if(length(rows) == 0) break; end;
		for i in 1:length(rows)
			x = rows[i]; 
			z = Int(floor(A[x]/2));
			A[x]-=2*z;
			T[x]+=z;
			right_topple = rand(Binomial(2*z,1/2))
			left_topple = z-right_topple; 
			if(x < N) A[x+1]+=right_topple; end; 
			if(x > 1) A[x-1]+=left_topple; end;
		end
	end
end


N = 500; 
num_samples = N^2; 
A_hist = zeros(num_samples,N)
@time begin
	for i in 1:num_samples
		A  = 2*ones(N);
		#A[center]+=1
		T = zeros(A)
		stochastic_stabilize!(A,T)
		A_hist[i,:] = A;
		if(i%N == 0) 
			#writedlm("A_hist",A_hist)
			println(mean(A))
		end
	end
end
#writedlm("A_hist",A_hist);


N = size(A_hist,2); 
center = Int(round(N/2));
corr_vec = [];
center = Int(round(N/2));
for i in center+1:N
	push!(corr_vec, cor(A_hist[:,center], A_hist[:,i]))
end


N_s = collect(1:length(corr_vec))



if(false)
z = Int(1e8)

@time begin
	v = 0 
	for ii in 1:(2*z)
		coin_flip = rand()
		if(coin_flip < 1/2)
			v+=1
		end
	end
end

@time  rand(Binomial(z,1/2))
end



A  = 2*ones(N);
T = zeros(A)
@time stochastic_stabilize!(A,T)