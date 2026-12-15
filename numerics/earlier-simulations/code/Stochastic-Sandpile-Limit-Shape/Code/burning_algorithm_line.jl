function stoch_stabilize_line!(s,t, is_lazy = false)
	N = length(s)
	while(true)
		rows = find(s.>1)
		if(length(rows) == 0) break; end; 
		for k in 1:length(rows)
			i = rows[k]
			val = Int(floor(s[i]/2))
			s[i]-=2*val;


			#non-lazy random walker
			if(!is_lazy)
				for jj in 1:(2*val)
					coin_flip = rand()
					if(coin_flip < 1/2)
						if(i < N) s[i + 1]+=1 end
					else
						if(i > 1) s[i-1]+=1 end
					end
				end
			else
				#lazy random walker
				for jj in 1:(2*val)
					coin_flip = rand()
					if(coin_flip < 1/3)
						if(i < N) s[i+1]+=1 end;
					elseif(coin_flip < 2/3)
						if(i > 1) s[i-1]+=1 end; 
					else
						s[i]+=1
					end
				end
			end
			t[i]+=val
		end
	end
end

function stochastic_add_line!(s,t)
  N = length(t)
  for k in 1:N
  	s[k]-=2*t[k];
  	for jj in 1:(2*t[k])
  		coin_flip = rand()
  		if(coin_flip < 1/2)
  			if(k < N) s[k+1]+=1; end; 
  		else
  			if(k > 1) s[k-1]+=1; end;
  		end
  	end
  end
end


#can you increase density through arbitrary firings on the boundary? 

#get a random recurrent configuration
N = 2000
s = 2*ones(N)
t = zeros(s)
stoch_stabilize_line!(s,t)


rand_recurrent = copy(s)


#fire the boundary 

rand_recurrent[1]+=N^2
t2 = zeros(rand_recurrent)
stoch_stabilize_line!(rand_recurrent,t2)
mean(rand_recurrent)





N = 10000
s = zeros(N)
t = zeros(s)

while(true)
	s[1]+=N
	s[N]+=N
	stoch_stabilize_line!(s,t)
	if(all(t.>=1)) break; end; 
end






