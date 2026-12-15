#example 1

function topple!(S, S_prev, T)
	isTopple = false; 
	for x in 3:(length(S)-2) 
		z = floor(Int, S_prev[x]/2);
		S[x] = S[x] - 2*z;  
		T[x] = T[x] + z; 
		if(z > 0) isTopple = true; end;
		for i in 1:z
			if(rand() < 1/2)
				S[x+1] +=1;
				S[x-1] +=1; 
			else
				S[x+2] +=1;
				S[x-2] +=1;
			end
		end
	end
	return isTopple; 
	
end


## example 2

function topple!(S, S_prev, T)
	isTopple = false; 
	for x in 3:(length(S)-2) 
		z = floor(Int, S_prev[x]/2);
		S[x] = S[x] - 2*z;  
		T[x] = T[x] + z; 
		if(z > 0) isTopple = true; end;
		for i in 1:(2*z)
			if(rand() < 1/2)
				S[x+1] +=1;
			else
				S[x-1] +=1; 
			end
		end
	end
	return isTopple; 
	
end

function compute(N, p)
	N = N+4; 
	S = fill(2,N) + (1*( rand(N) .< p) - 1*(rand(N) .< p));
	S_prev = fill(1,N)
	T = fill(0, N); 
	while(true)
		copyto!(S_prev, S)
		S[1:2] .= S_prev[1:2] .= S[end-1:end] .= S_prev[end-1:end] .= 0; 
		isTopple = topple!(S, S_prev, T)
		if(isTopple == false) break; end
	end

	S = S[3:end-2]; T = T[3:end-2]; 
	return S, T; 
end



num_p = 32; 
N = 10000; 
ps = range(0,1,length=num_p)
mean_vec = fill(0.0, num_p); 

@time Threads.@threads for i in 1:num_p
	S,T = compute(N,p); 
	mean_vec[i] = sum(S)/length(S); 
end


plot(ps, mean_vec, xlabel = "p", label = false)






Ns = 100:100:1000
mean_vec = fill(0.0, length(Ns)); 

@time Threads.@threads for i in 1:length(Ns);
	S,T = compute(Ns[i],0); 
	mean_vec[i] = sum(S)/length(S); 
end


plot(Ns, mean_vec, xlabel = "N", label = false)