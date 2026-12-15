using Plots
## drop a stream of walkers at the origin and run IDLA
function update_stochastic_walkers!(A)
	A_prev = copy(A); 
	for x in 2:(N-1) 
		k = div(A_prev[x], 2);
		for i in 1:k 
			A[x]-=2; 
			if(rand() < 1)
				A[x+1] +=1
				A[x-1] +=1
			elseif(rand() < 1/2)
				A[x+1] +=2
			else
				A[x-1] += 2
			end
		end
	end
end

function Laplac(T)
	N = length(T);
	G = fill(0.0, N)
	for x in 2:(N-1) 
		G[x] = -T[x] + T[x+1] + T[x-1]; 
	end
	return G; 
end




k = 4
N = 10^k; M = div(N,2); 
A = fill(0.0, N);
S = fill(0.0, N); 
M = div(N,2); 
kk = div(N,8); 
A[M-kk:M+kk] .= 2; 
S[M-kk:M+kk] .= 2; 
As = []
Ss = []; 


@time for i in 1:N^2
	#produce particle at N
	#if(rand() > 1/N) 
	#	A[M] += 1
	#end
	update_stochastic_walkers!(A)
#	update_sand!(S)
	if(i%N == 0)
		push!(As, smooth_A(floor(Int, 10^(k/2)),A))
#		push!(Ss, smooth_A(floor(Int, 10^(k/2)),S))
	end
	if(all(A.<=1)) break; end
end



NN = length(As[1])
xs = range(-1,1,NN);
## divisible sandpile 
S = fill(0.0, NN); 
T = fill(0.0, NN); 
#S[div(NN,2)] = sum(As[1])
M = div(NN,2);  kk = div(NN,8); S[M-kk:M+kk] .= 2; 
@gif for i in 1:length(As)
	#if(i%10 == 0) global S = S + Laplac(max.(S.-0.95,0)); end
	plot(xs, As[i], label = "Stochastic sandpile", ylim = (0,2))
	#plot!(xs, S, label = "Sandpile"); 
end









