function stochastic_stabilize_cpu!(S,q)
	T = fill(0, N); 
	isTopple = true; 
	while(isTopple)
		isTopple = false;
		for x in 2:(N-1)
			if(S[x] >= 2)
				isTopple = true; 
				T[x] +=1; 
				S[x] -= 2
				z = rand(); 
				if(z < q)
					S[x+1] += 1; S[x-1] +=1; 
				elseif(z < q + (1-q)/2)
					S[x+1] += 2; 
				else
					S[x-1] +=2; 
				end
			end
		end
	end
	return T;
end

N = 2^10; M = div(N,2); 
# S = fill(0, N); 
# S[M] = M; 
# @time T = stochastic_stabilize_cpu!(S, 1/2);




num_q = 20; 
qs = range(0, 1, length=num_q)
q_dens = fill(0.0, num_q); 
for i in 2:num_q
	q = qs[i]; 
	S = fill(0, N); 
	S[M] = M; 
	@time T = stochastic_stabilize_cpu!(S, q);
	q_dens[i] = sum(S[T.>100])/sum(T.>100);
end

q_cpu = q_dens[2:end]; 

plot(qs[2:end], q_cpu, label = false)


##0.925589836660617 for q = 1/2
