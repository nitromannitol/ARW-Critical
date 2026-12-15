# ## tune the sleep rate to a specific wired chain density

# include("ARW_init.jl");
# include("ARW_gpu_init.jl");


# ## return stabilization of all 1s
function run_wired_chain(N, q)
	A = fill(Int32(1), N, N); A[1,:] .= A[end,:] .= A[:,1] .= A[:,end] .= 0;
	@time S1,T1 = stabilize_gpu!(cu(A), q);

	## return density of middle fourth
	N1 = floor(Int, N/4); N2 = ceil(Int, 3*N/4); 
	S = S1[N1:N2,N1:N2]
	return sum(S)/length(S); 
end


## about 50% of the 0s are at even sites
# z = 0; s = 0; 
# for x in 1:size(S,1), y in 1:size(S,2)
# 	if((x+y)%2 == 0)
# 		z += 1;
# 		if(S[x,y] == 0)
# 			s +=1;
# 		end
# 	end 

# end



# ## via binary search, return a tuple of
# ## sleep probabilities between 
# ## which wired chain has density den lies 
# function getDensity(N, dens, num_iters = 10, q_upper = 0.99f0, q_lower = 0.01f0)
# 	for i in 1:num_iters
# 		qq = (q_upper + q_lower)/2; 
# 		@time middle_dens = run_wired_chain(N, qq);
# 		if(dens > middle_dens)
# 			q_lower = qq
# 		elseif(dens < middle_dens)
# 			q_upper = qq
# 		end
# 		println((q_lower, q_upper))
# 	end

# 	return q_lower, q_upper
# end


# ## compute density over q
num_q = 20; 
qs = range(0f0,1f0,num_q)
dens_vec = fill(0.0, num_q); dens_vec[end] =1;
N = 2^10; 
for i in 2:(num_q-1)
	println("computing: $(qs[i])");
	@time dens_vec[i] = run_wired_chain(N, qs[i]);
	println("density vec: $(dens_vec[i])")
end


plot(qs, dens_vec, label = false, xlabel = "q", title = "Density of wired chain over sleep rate, N = $(N)")


# for alpha in range(0, 3/2, length = 100)
# 	plot(qs, dens_vec, label = false, xlabel = "q", title = "Density of wired chain over sleep rate, N = $(N)")
# 	display(plot!(qs, log.(qs.+1).^(alpha)))
# 	println(alpha)
# 	if(readline() == "stop") break; end
# end



#plot(getSleepFromQ.(qs), dens_vec, label = false, xlabel = "sleep rate", title = "Density of wired chain over sleep rate, N = $(N)")



### fit curve using least squares
# x = qs; y = dens_vec; 
# A = [x.^(1/2) x]
# p = A\dens_vec;
# plot(x,y,label="Observations", legend=:topleft, markersize = 4, color = "black")
# plot!(x, A*p, label = "Line fit", dpi = 512)

# ## see if data has correlations
# plot(x, y-A*p)


# N = 2^10; 
# getDensity(N, 1/2f0, 10, 0.4f0, 0.3f0)

# f(q) = -3/4*q^2 + 7/4*q;
# plot!(qs, f.(qs), label = false)



# N = 500; dens = 0.5; 
# q_lower, q_upper = getDensity(N, dens);
# qq = (q_upper + q_lower)/2; 
# sleep_rate = getSleepFromQ(qq);



# qq = 5/9f0; N = 2^10; 
# run_wired_chain(N, qq)