#in 1D can you find the solution to a Dirichlet problem? 




#explore stack to find a harmonic function is it unique? 

function buildFunction(v, instruction_stack, boundary_L, boundary_R)
	N = length(v);
	s = zeros(N);






	z = 0; 
	#first do left boundary case 
	for k in 1:(2*abs(boundary_L))
		if(instruction_stack[1,k] < 1/2)
			z = z + sign(boundary_L)
		end
	end

	if(N > 1)
		for k in 1:(2*abs(v[2]))
			if(instruction_stack[3,k] > 1/2)
				z = z + sign(v[2]);
			end
		end
	end

	s[1] = -2*v[1] + z; 


	z = 0; 
	#then do right boundary 
	for k in 1:(2*abs(boundary_R))
		if(instruction_stack[N+2,k] > 1/2)
			z = z + sign(boundary_R)
		end
	end

	if(N > 1)
		for k in 1:(2*abs(v[N-1]))
			if(instruction_stack[N-1+1,k] < 1/2)
				z = z + sign(v[N-1]);
			end
		end
	end

	if(N ==1)
		s[1]+=z
	else
		s[N] = -2*v[N] + z; 
	end


	for i in 2:(N-1)
			z = 0; 
			z = z-2*v[i]; 

		for k in 1:(2*abs(v[i-1]))
			if(instruction_stack[i-1+1,k] < 1/2)
				z = z + sign(v[i-1])
			end
		end

		for k in 1:(2*abs(v[i+1]))
			if(instruction_stack[i+1+1,k] > 1/2)
				z = z + sign(v[i+1])
			end
		end


		s[i] = z; 

	end
	return s
end





#build stack of instructions 
#if instruction_stack[k,z] < 1/2  topple to left, otherwise topple to right
N = 100; 
v = zeros(N)
k = 1000; 

instruction_stack = zeros(N+2, 2*k+10)
for kk in 1:size(instruction_stack,1)
	for z in 1:size(instruction_stack,2)
		instruction_stack[kk,z] = rand()
	end
end



#v_0 = 0 v_{N+1} = 1
boundary_L = 0; boundary_R = 1; 


v = [-1; 2]
s = buildFunction(v, instruction_stack, boundary_L, boundary_R)


for v in combinations(-k:k,N)
	s = buildFunction(v, instruction_stack, boundary_L, boundary_R)
	if(all(s.==0))
	#if(sum(s) == 0)
		println(v)
		break; 
	end
end


M = 10; 
N = 10000; 
x_old = M; 
v = zeros(N)
for k in 1:N 
	x = 0;
	z = 0;  
	while(true)
		if(rand() < 1/2)
			x = x + 1;
		else
			z = z + 1; 
		end
		if(rand() < 1/2)
			x = x + 1;
		else
			z = z + 1; 
		end
		if(x > x_old)
			break;
		end
	end
	v[k] = x + z; 
	x_old = z; 
end
	





M = 10; 
N = 100000; 
x_old = M; 
v = zeros(N)
for k in 1:N 
	x = 0;
	z = 0;  
	while(true)
		if(rand() < 1/2)
			x = x + 1;
		else
			z = z + 1; 
		end
		if(x > x_old)
			break;
		end
	end
	v[k] = (x + z)/2; 
	x_old = z; 
end
	

num_N = 100;
min_N = 500
max_N = 10000; 
N_s = linspace(min_N,max_N,num_N)
N_s = Int.(round.(N_s));

max_size = zeros(num_N);
sum_size = zeros(num_N);
avg_sandpile = zeros(num_N)

for k in 1:num_N
	N = N_s[k];

	s = zeros(N)
	t = zeros(s)

	while(true)
		s[1]+=N
		s[N]+=N
		stoch_stabilize_line!(s,t)
		if(all(t.>=1)) break; end; 
	end

	max_size[k] = maximum(t); 
	sum_size[k] = sum(t);
	avg_sandpile[k] = mean(s);
end


#N = 100



function long_range_stabilize!(A, T, k = 1)
    row, col = findn(A.>3);
    N = size(A,1)
    while(true)
    	row, col = findn(A.>3);
    	if(length(row) == 0) break; end; 
        for i in 1:length(row)
        	x = row[i]; y = col[i]; 
        	A[x,y]-=4;
        	T[x,y]+=1;
            if(x > k) A[x - k, y] +=1 ; end
	    	if(x < N-k+1) A[x + k, y] +=1; end
	    	if(y >k) A[x, y-k] += 1; end; 
	    	if(y < N-k+1) A[x, y+k] +=1; end; 
    	end
	end
end





N = 400;
center = Int(round(N/2));
radius = Int(round(N/3));
A1 = zeros(N,N)
for i in -radius:radius
	for j in -radius:radius
		x = i + center; 
		y = j + center; 
		A1[x,y]=4;
	end
end

k = 1
T  = zeros(A1); 
long_range_stabilize!(A1,T,k)



function corner_range_stabilize!(A, T)
    row, col = findn(A.>3);
    N = size(A,1)
    while(true)
    	row, col = findn(A.>3);
    	if(length(row) == 0) break; end; 
        for i in 1:length(row)
        	x = row[i]; y = col[i]; 
        	A[x,y]-=4;
        	T[x,y]+=1;
            if(x > 1 && y > 1) A[x - 1, y-1] +=1 ; end
	    	if(x > 1 && y < N) A[x - 1, y+1] +=1 ; end
            if(x < N && y > 1) A[x + 1, y-1] +=1 ; end
            if(x < N && y < N) A[x + 1, y+1] +=1 ; end
    	end
	end
end


N = 1000;
center = Int(round(N/2));
radius = Int(round(N/4));
A = zeros(N,N); 
for i in -radius:radius
	for j in -radius:radius
		x = i + center; 
		y = j + center; 
		A[x,y]=4;
	end
end

T  = zeros(A); 
corner_range_stabilize!(A,T)




