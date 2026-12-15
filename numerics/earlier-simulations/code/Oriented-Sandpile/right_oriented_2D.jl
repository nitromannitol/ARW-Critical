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


######################################################
######################################################
######################################################
#### ##  Abelian Sandpile Right_Oriented ## ## ## ## #
######################################################
######################################################
######################################################

N = 5000;
center = Int(round(N/2));
T = spzeros(N,N); 
start_x = center; 
start_y = 1; 
T[start_x,start_y]+=Int(round.((N^(3/2)/2)));
A = spzeros(N,N);
p1= 0; p2 = 0.3; 
#A = -1*(rand(N,N).<p1) + -2*(rand(N,N).<p2)

curr_inds = Set([(start_x,start_y)])
push!(curr_inds, (start_x,start_y))

max_y = start_y; 
max_x = start_x;
min_x = start_x; 


for i in 2:N 
	curr_inds_new = Set([]); 
	for jj in curr_inds
		x,y = jj;
		if(min(x,y) < 1 || max(x,y) > N) continue end;

		z = T[x,y];
		if(y < N) A[x,y+1]+=z;  push!(curr_inds_new, (x,y+1)) end
		if(x > 1 && y < N) A[x-1,y+1]+=z;push!(curr_inds_new, (x-1,y+1)) end; 
		if(x < N && y < N) A[x+1,y+1]+=z;push!(curr_inds_new, (x+1,y+1)) end; 
	end
	for jj in curr_inds_new
		x,y = jj;
		if(rand() < p1) A[x,y]-=1; end; 
		if(rand() < p2) A[x,y]-=2; end; 
		if(min(x,y) < 1 || max(x,y) > N) continue end;
		if(A[x,y] <= 0) continue end; 
		max_y = max(max_y, y); 
		max_x = max(max_x, x); 
		min_x = min(min_x, x); 

		T[x,y] = floor(A[x,y]/3); 
		A[x,y] = (A[x,y]%3); 
	end
	curr_inds = copy(curr_inds_new); 


end

A[T.==0]=Int(round(mean(A[T.>0])));
offset = 20; 
min_x = max(min_x-offset,1); 
max_x = min(max_x+offset,N)
max_y = min(max_y+offset,N)


A_trunc = A[min_x:max_x,1:max_y]
clf()
imshow(A_trunc)
imsave("Oriented_Right_p1_05_p2_05_N=10000",full(A_trunc),cmap="jet")

convert $file -trim trimmed-$file;
width=$(identify -format "%w" trimmed-$file)
height=$(identify -format "%h" trimmed-$file)
w2=$(expr $width / 1)
zz=$(echo $w2\x$w2)
convert trimmed-$file -resize $w2\x$w2\! z-$file;



######################################################
######################################################
######################################################
#### ##  Stochastic Sandpile Right_Oriented ## ## ## #
######################################################
######################################################
######################################################
N = 500;
center = Int(round(N/2));
T = spzeros(N,N); 
start_x = center; 
start_y = 1; 
T[start_x,start_y]+=Int(round.((N^(3/2)/2)));
A = spzeros(N,N);
p1= 0; p2 = 0 
#A = -1*(rand(N,N).<p1) + -2*(rand(N,N).<p2)

curr_inds = Set([(start_x,start_y)])
push!(curr_inds, (start_x,start_y))

max_y = start_y; 
max_x = start_x;
min_x = start_x; 


for i in 2:N 
	curr_inds_new = Set([]); 
	for jj in curr_inds
		x,y = jj;
		if(min(x,y) < 1 || max(x,y) > N) continue end;

		z = T[x,y];
		for k in 1:(3*z)
			coin_flip = rand(); 
			if(coin_flip < 1/3)
				if(y < N) A[x,y+1]+=1;  push!(curr_inds_new, (x,y+1)) end
			elseif(coin_flip < 2/3)
				if(x > 1 && y < N) A[x-1,y+1]+=1;push!(curr_inds_new, (x-1,y+1)) end; 
			elseif(coin_flip < 1)
				if(x < N && y < N) A[x+1,y+1]+=1;push!(curr_inds_new, (x+1,y+1)) end; 
			end
		end

	end
	for jj in curr_inds_new
		x,y = jj;
		if(rand() < p1) A[x,y]-=1; end; 
		if(rand() < p2) A[x,y]-=2; end; 
		if(min(x,y) < 1 || max(x,y) > N) continue end;
		if(A[x,y] <= 0) continue end; 
		max_y = max(max_y, y); 
		max_x = max(max_x, x); 
		min_x = min(min_x, x); 

		T[x,y] = floor(A[x,y]/3); 
		A[x,y] = (A[x,y]%3); 
	end
	curr_inds = copy(curr_inds_new); 


end

A[T.==0]=Int(round(mean(A[T.>0])));
offset = 20; 
min_x = max(min_x-offset,1); 
max_x = min(max_x+offset,N)
max_y = min(max_y+offset,N)
A_trunc = A[min_x:max_x,1:max_y]
clf()
imshow(A_trunc)



######################################################
######################################################
######################################################
#### ##  IDLA Right_Oriented ## ## ## ## ############
######################################################
######################################################
######################################################

N = 5000;
center = Int(round(N/2));
T = spzeros(N,N); 
start_x = center; 
start_y = 1; 
A = spzeros(N,N);
max_y = start_y; 
max_x = start_x;
min_x = start_x; 
for k in 1:Int(round.((N^(3/2))))
	curr_x,curr_y = start_x, start_y; 
	while(true)
		if(max(curr_x,curr_y)>N) break; end;
		if(min(curr_x,curr_y)<1) break; end;
		if(A[curr_x,curr_y] ==1)
			T[curr_x,curr_y]+=1
			coin_flip = rand(); 
			curr_y+=1;
			if(coin_flip < 1/3)
				#do nothing
			elseif(coin_flip<2/3)
				curr_x+=1;
			elseif(coin_flip<1)
				curr_x-=1;
			end
		else
			A[curr_x,curr_y]=1
			max_y = max(max_y, curr_y); 
			max_x = max(max_x, curr_x); 
			min_x = min(min_x, curr_x); 
			break;
		end
	end
end


A[T.==0]=0; 
offset = 20; 
min_x = max(min_x-offset,1); 
max_x = min(max_x+offset,N)
max_y = min(max_y+offset,N)
A_trunc = A[min_x:max_x,1:max_y]


######################################################
######################################################
######################################################
#### ##  Divisible Sandpile Right_Oriented ## ## ## ## 
######################################################
######################################################
######################################################
N = 1000;
center = Int(round(N/2));
T = spzeros(N,N); 
start_x = center; 
start_y = 1; 
T[start_x,start_y]+=Int(round.((N^(3/2))));
A = spzeros(N,N);
p1= 0; p2 = 0; 
#A = -1*(rand(N,N).<p1) + -2*(rand(N,N).<p2)

curr_inds = Set([(start_x,start_y)])
push!(curr_inds, (start_x,start_y))

max_y = start_y; 
max_x = start_x;
min_x = start_x; 


for i in 2:N 
	curr_inds_new = Set([]); 
	for jj in curr_inds
		x,y = jj;
		if(min(x,y) < 1 || max(x,y) > N) continue end;

		z = T[x,y];
		if(y < N) A[x,y+1]+=z;  push!(curr_inds_new, (x,y+1)) end
		if(x > 1 && y < N) A[x-1,y+1]+=z;push!(curr_inds_new, (x-1,y+1)) end; 
		if(x < N && y < N) A[x+1,y+1]+=z;push!(curr_inds_new, (x+1,y+1)) end; 
	end
	for jj in curr_inds_new
		x,y = jj;
		if(rand() < p1) A[x,y]-=1; end; 
		if(rand() < p2) A[x,y]-=2; end; 
		if(min(x,y) < 1 || max(x,y) > N) continue end;
		if(A[x,y] <= 0) continue end; 
		max_y = max(max_y, y); 
		max_x = max(max_x, x); 
		min_x = min(min_x, x); 

		T[x,y] = max((A[x,y]-3),0)/3;
		if(T[x,y]>0) A[x,y] = 3; end
	end
	curr_inds = copy(curr_inds_new); 
end

A[T.==0]=-1;
offset = 20; 
min_x = max(min_x-offset,1); 
max_x = min(max_x+offset,N)
max_y = min(max_y+offset,N)


A_trunc = A[min_x:max_x,1:max_y]
clf()
imshow(A_trunc)


######################################################
######################################################
######################################################
#### ##  Rotor-Router Right_Oriented ## ## ## ## #####
######################################################
######################################################
######################################################
N = 5000;
center = Int(round(N/2));
T = spzeros(N,N); 
A = spzeros(N,N);
start_x = center; 
start_y = 1; 
#rotors = rand(0:3,N,N)
rotors = 0*ones(N,N)
p1 = 0; 
p2 = 0.1; 
for i in 1:N 
	for j in 1:N
		if(rand() < p1)
			rotors[i,j] = (1+rotors[i,j])%3
		end
		if(rand() < p2)
			rotors[i,j] = (2+rotors[i,j])%3
		end
	end
end


max_y = start_y; 
max_x = start_x;
min_x = start_x; 
for k in 1:Int(round.((N^(3/2))))
	curr_x,curr_y = start_x, start_y; 
	while(true)
		if(max(curr_x,curr_y)>N) break; end;
		if(min(curr_x,curr_y)<1) break; end;
		if(A[curr_x,curr_y]==1)
			T[curr_x,curr_y]+=1
			if(rotors[curr_x,curr_y] == 0)
				rotors[curr_x,curr_y]=1; #rotate rotor
			elseif(rotors[curr_x,curr_y] == 1)
				rotors[curr_x,curr_y]=2;
				curr_x+=1;
			elseif(rotors[curr_x,curr_y] == 2)
				rotors[curr_x,curr_y]=0;
				curr_x-=1;
			end
			curr_y+=1;
		else
			A[curr_x,curr_y]=1
			max_y = max(max_y, curr_y); 
			max_x = max(max_x, curr_x); 
			min_x = min(min_x, curr_x); 
			break;
		end
	end
end


A[T.==0]=-1; 
rotors[T.==0]=-1;
offset = 20; 
min_x = max(min_x-offset,1); 
max_x = min(max_x+offset,N)
max_y = min(max_y+offset,N)
A_trunc = A[min_x:max_x,1:max_y]
rotors_trunc = rotors[min_x:max_x,1:max_y]
clf()
imshow(rotors_trunc,cmap="terrain_r")







