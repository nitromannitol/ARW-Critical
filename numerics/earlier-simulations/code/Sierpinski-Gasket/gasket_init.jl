using Distributions
using PyPlot

#stabilize sandpile on the gasket
function gasketStabilize!(S, T, NN, neighbor_dict)
	while(true)
		inds = find(S.>=NN); 
		for i in inds
			curr_NN = neighbor_dict[i]; 
			#topple 
			S[i]-=length(curr_NN);
			T[i]+=1;
			for n in curr_NN
				S[n]+=1
			end
		end
		if(length(inds) == 0) break; end;
	end
end

#stabilize sandpile on the gasket
function gasket_rand_Stabilize!(S, T, NN, neighbor_dict)
	while(true)
		inds = find(S.>=NN); 
		for i in inds
			curr_NN = neighbor_dict[i]; 
			#topple 
			S[i]-=length(curr_NN);
			T[i]+=1;

			for i in 1:length(curr_NN)
				n = rand(curr_NN)
				S[n]+=1
			end
		end
		if(length(inds) == 0) break; end;
	end
end

function showGasketPile(S,T, V, sz)
	clf();
	#map sandpile to thing

	#this is so you don't have repeat labels
	z_0 = 0; 
	z_1 = 0; 
	z_2 = 0; 
	z_3 = 0; 
	z_inf = 0; 
	z_m1 = 0
	mrk = "."; 

	for i in 1:length(S)
		VV = V[i]; 
		if(T[i] == 0 && S[i] > -Inf) continue; end; 
		x = VV[1]; y = VV[2]; 
		if(S[i] == 0)
			if(z_0 == 0)
				scatter(x,y,color="purple",s=sz, label = "0", marker = mrk); 
				z_0+=1; 
			else
				scatter(x,y,color="purple",s=sz, marker = mrk); 
			end

		end
		if(S[i] == -1)
			if(z_m1 == 0)
				scatter(x,y,color="yellow",s=sz, label = "-1", marker = mrk); 
				z_m1=+1;
			else
				scatter(x,y,color="yellow",s=sz, marker = mrk);  
			end
		end


		if(S[i] == 1)
			if(z_1 == 0)
				scatter(x,y,color="green",s=sz, label = "1", marker = mrk); 
				z_1=+1;
			else
				scatter(x,y,color="green",s=sz, marker = mrk);  
			end
		end

		if(S[i] == 2)
			if(z_2 == 0)
				scatter(x,y,color="pink",s=sz, label = "2", marker = mrk);  
				z_2=+1
			else
				scatter(x,y,color="pink",s=sz, marker = mrk); 
			end
		end
		if(S[i] == 3)
			if(z_3 == 0)
				scatter(x,y,color="blue",s=sz, label = "3", marker = mrk);  
				z_3+=1
			else
				scatter(x,y,color="blue",s=sz, marker = mrk); 
			end
		end
		if(S[i] == -Inf)
			if(z_inf == 0)
				scatter(x,y,color="black",s=sz, label = "sink", marker = mrk); 
				z_inf+=1; 
			else
				scatter(x,y,color="black",s=sz, marker = mrk); 
			end
		end
	end
end

function getIdentity(NN, neighbor_dict)
	N = length(NN); 
	S = zeros(N);
	T = zeros(S); 


	sink_inds = find(NN.==2);
	S[sink_inds] = -Inf;
	old_S = copy(S); 

	while(true)
		#fire the three sink verticies
		for s in sink_inds
			curr_NN = neighbor_dict[s]; 
			#topple 
			for n in curr_NN
				S[n]+=1
			end
		end

		gasketStabilize!(S, T, NN, neighbor_dict)
		if(old_S == S) break; end;
		old_S = copy(S); 
	end

	return S, T; 

end

function buildGasket(level)


	V_0 = [ [0,0], [1,0], [1/2,sqrt(3)/2]];
	E_0 = [ [[0,0], [1,0]], [[0,0], [1/2,sqrt(3)/2]],  [[1,0], [1/2,sqrt(3)/2]]]; 

	

	curr_V = V_0; 
	curr_E = E_0;

	for k in 1:level 
		z1 = [2.0^(k-1), 0]; 
		z2 = [2.0^(k-2), 2.0^(k-2)*sqrt(3)]; 

		V = []; 
		for v in curr_V; 
			push!(V,v);
			push!(V,v+z1); 
			push!(V,v+z2); 

			end
		E = []; 
		for edg in curr_E
			push!(E, edg); 
			e1 = edg[1]; 
			e2 = edg[2]; 

			push!(E, [ e1+z1, e2+z1]); 
			push!(E,  [ e1+z2, e2+z2]); 
		end
		curr_V = V; 
		curr_E = E; 
	end



	V = unique(curr_V); 
	E = unique(curr_E); 


	N = length(V); 
	#first, map each vertex to a coordinate 
	DD = Dict();
	for i in 1:N
		v_x = V[i]; 
		DD[v_x] = i; 
	end





	#now build adjacency matrix
	A = zeros(N,N); 
	for k in 1:length(E)
		e = E[k];
		start_vertex = e[1]; 
		end_vertex = e[2]; 
		A[DD[start_vertex], DD[end_vertex]] = 1; 
		A[DD[end_vertex], DD[start_vertex]] = 1; 
	end

	#build a dictionary of each vertex to its neighbors
	neighbor_dict = Dict(); 
	for k in 1:N 
		neighbors = findn(A[k,:].==1);
		neighbor_dict[k] = neighbors; 
	end
	NN = sum(A,2); 
	
	return V, A, neighbor_dict, NN; 
end



function averageOverBoxes(K, b)
    m,n = size(K); 
    mm = Int(floor(m/b)); 
    nn = Int(floor(n/b));
    KK = zeros(mm,nn); 
    for i in 1:mm
        for j in 1:nn 
            KK[i,j] = mean(K[(i-1)*b+1:i*b,(j-1)*b+1:j*b])
        end
    end
    return KK
end
