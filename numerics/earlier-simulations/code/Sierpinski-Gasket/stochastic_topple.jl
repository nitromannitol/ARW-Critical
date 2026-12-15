#build sierpinksi gasket graph 
level = 6; 
V,A,neighbor_dict, NN = buildGasket(level)
N = length(V); 



#single source 
S_ss = zeros(N); 
T_ss = zeros(S_ss);
S_ss[1]+=Int(round(2*N));
@time gasket_rand_Stabilize!(S_ss, T_ss, NN, neighbor_dict)


#writedlm("Data/SS_stochastic_depth8_S", S_ss);
#writedlm("Data/SS_stochastic_depth8_T", T_ss);



close("all")
ioff();
figure()
showGasketPile(S_ss,T_ss,V,10)
axis("off")
title("Stochastic Single Source");
legend(); 
savefig("figures/SS_stochasic_depth6_1")


