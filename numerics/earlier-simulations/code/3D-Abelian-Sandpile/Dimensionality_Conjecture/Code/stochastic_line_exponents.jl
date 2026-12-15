close("all")
function stochastic_stabilize!(A,T)
	N = size(A,1); 
	while(true)
		rows = findn(A.>=2);
		if(length(rows) == 0) break; end;
		for i in 1:length(rows)
			x = rows[i]; 
			z = floor(A[x]/2);
			A[x]-=2*z;
			T[x]+=z;
			for ii in 1:(2*z)
				coin_flip = rand()
				if(coin_flip < 1/2)
					if(x < N)
						A[x+1]+=1
					end
				elseif(coin_flip <1)
					if(x > 1)
						A[x-1]+=1
					end
				end
			end
		end
	end
end




#hyperuniformity something like this

if(false)
	num_N = 20; 
	N_s = Int.(round.(collect(linspace(5,100,num_N)))); 
	min_v = [];
	max_v = []; 
	num_samples = Int(1e2);
	var_vec =[]
	mean_vec = []


	for N in N_s; 
		
		@time begin
			dens_vec = zeros(num_samples)
			for i in 1:num_samplesw
				A  = 2*ones(N);
				T = zeros(A)
				stochastic_stabilize!(A,T)
				dens_vec[i] = mean(A); 
			end
		end


		push!(var_vec, maximum(dens_vec) - minimum(dens_vec))
		push!(mean_vec, mean(dens_vec));


	end
end

if(true)
	num_N = 10; 
	N_s = Int.(round.(collect(linspace(100,500,num_N)))); 
	num_samples = 10
	corr_vec = [] 


	for N in N_s; 
		center = Int(round(N/2));
		x_coord = Int(round(N/4));
		@time begin
			center_val = zeros(num_samples)
			x_coord_val =  zeros(num_samples)

			for i in 1:num_samples
				A  = 2*ones(N);
				#A[center]+=1
				T = zeros(A)
				stochastic_stabilize!(A,T)
				center_val[i] = A[center];
				x_coord_val[i] = A[x_coord]; 
			end
		end


		push!(corr_vec, cor(center_val,x_coord_val))
		writedlm(string("corr_vec_N=",N),corr_vec)


	end
end

#figure()
#plot(N_s,corr_vec);

