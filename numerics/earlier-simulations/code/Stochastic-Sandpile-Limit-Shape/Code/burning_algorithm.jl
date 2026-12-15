function stoch_stabilize!(A, T)
    row, col = findn(A.>3);
    N = size(A,1)
    while(true)
        for i in 1:length(row)
        	x = row[i]; y = col[i]; 
        	A[x,y]-=4;
        	T[x,y]+=1;
        	for kk in 1:4
        		coin_flip = rand()
            	if(coin_flip < 1/4) 
            		if(x > 1) A[x - 1, y] +=1 ; end
			    elseif(coin_flip < 1/2) 
			    	if(x < N) A[x + 1, y] +=1; end
			    elseif(coin_flip < 3/4) 
			    	if(y > 1) A[x, y-1] += 1; end; 
			    else
			    	if(y < N) A[x, y+1] +=1; end; 
			    end
			end
		end
        row, col = findn(A.>3);
        if(length(row) == 0) break; end; 
    end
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




N = 100
B = zeros(N,N)
for i in 1:N 
	B[1,i]+=1
	B[i,1]+=1
	B[N,i]+=1
	B[i,N]+=1
end

#get "the identity"
A = N^2*B; 
T = zeros(N,N)
stoch_stabilize!(A, T)

ID = copy(A); 


##now check if an approximate version of the burning algorithm holds

A = ID + N^2*B; 
T2 = zeros(A)

stoch_stabilize!(A, T2)


N = 100
B = zeros(N,N)
for i in 1:N 
	B[1,i]+=1
	B[i,1]+=1
	B[N,i]+=1
	B[i,N]+=1
end

A = copy(ID)
T = zeros(A)

while(true)
	T2 = zeros(B)
	A = A + B; 
	stoch_stabilize!(A, T2)
	T = T + T2
	clf()
	#imshow(A)
	imshow(T2)
	println(mean(A[T.>0]))
	if(all(T2.>=1)==true) break; end; 
	readline()
end





N = 100
B = zeros(N,N)
for i in 1:N 
	B[1,i]+=1
	B[i,1]+=1
	B[N,i]+=1
	B[i,N]+=1
end

A = copy(ID); 
T = zeros(A)

while(true)
	T2 = zeros(B)
	A = A + B; 
	stoch_stabilize!(A, T2)
	T = T + T2
	clf()
	#imshow(A)
	imshow(T2)
	if(all(T2.>=1)==true) break; end; 
	readline()
end










