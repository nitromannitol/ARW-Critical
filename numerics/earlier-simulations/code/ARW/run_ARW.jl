include("ARW_gpu_init.jl");


N = 2^10; M = div(N,2); 
qq = 0.3325f0;  
A = fill(Int32(0), N, N); A[M,M] = M^2; 

println("running stationary ss ARW with N = $(N) and q=$(qq)")
@time S,T = stabilize_gpu!(cu(A), qq);
println("density is $(sum(S[T.>0])/sum(T.>0))");


using FileIO,Colors, IndirectArrays, DelimitedFiles
c0 = colorant"white"
c1 = colorant"blue"
c2 = colorant"red"
c_p = [c0, c1, c2]
Z = fill(0,size(S));
for x in 1:size(A,1), y in 1:size(A,2)
	if(S[x,y] == 0 && T[x,y] > 0) 
		Z[x,y] = 2;
		elseif(S[x,y] == 1)
		Z[x,y] = 3
		else
		Z[x,y] =1;
	end
end


A_c = IndirectArray(Z, c_p);
save("box_ARW_$(qq)_$(N).png", A_c); 
writedlm("box_ARW_$(qq)_$(N)_S", S); 
writedlm("box_ARW_$(qq)_$(N)_T", T); 


