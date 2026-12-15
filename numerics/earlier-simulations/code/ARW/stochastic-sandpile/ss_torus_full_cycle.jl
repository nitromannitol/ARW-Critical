include("ss_torus_gpu_init.jl");

num_N = 20
Ns = [2^k for k in 6:12]; num_N = length(Ns);
total_odometer = fill(0.0, num_N);
q = 1/2;
num_iters = 20; 
for i in 1:num_N
	N = ceil(Int, Ns[i]);
	for k in 1:num_iters
		S = fill(0, N); S[div(N,2)]=N-1;
		@time S,T = stabilize_gpu_1D(cu(S), q);
		total_odometer[i] += sum(T);
	end
	println(total_odometer[i]/num_iters);
end
plot(log.(Ns), log.(total_odometer), label= false, title = "Filled")




Ns = [2^k for k in 6:12]; num_N = length(Ns);
total_odometer_s = fill(0.0, num_N);
q = 1;
num_iters = 20; 
for i in 1:num_N
	N = ceil(Int, Ns[i]);
	for k in 1:num_iters
		S = fill(0, N); S[div(N,2)]=N-1;
		@time S,T = stabilize_gpu_1D(cu(S), q);
		total_odometer_s[i] += sum(T);
	end
	println(total_odometer_s[i]/num_iters);
end
plot(log.(Ns), log.(total_odometer_s), label= false, title = "Half-filled and sandpile")



# for k in 10:15

# N = 2^k; 
# S = fill(Int16(0), N); S[div(N,2)]=div(N,2);
# @time S,T = stabilize_gpu_1D(cu(S), 1);
# println(sum(T)/N^2)
# end