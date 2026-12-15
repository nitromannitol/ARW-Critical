#the sleeping is important

function act_stabilize!(A, T)
    row, col = findn(A.>1);
    N = size(A,1)
    while(true)
        for i in 1:length(row)
        	x = row[i]; y = col[i]; 
            val = A[x,y]
            A[x,y]-=val;
            T[x,y]+=val; 
        	for kk in 1:val
                zz = rand(1:5)
                if(zz == 1)
                    A[x,y]+=1;
                elseif(zz==2)
                    if(x > 1) A[x-1,y]+=1; end;
                elseif(zz==3)
                    if(x < N) A[x+1,y]+=1; end;
                elseif(zz==4)
                    if(y > 1) A[x,y-1]+=1; end;
                elseif(zz==5)
                    if(y < N) A[x,y+1]+=1; end; 
                end
            end
		end
        row, col = findn(A.>1);
        if(length(row) == 0) break; end; 
    end
end

N = 300
A = 2*ones(N,N)
T = zeros(A);

act_stabilize!(A,T)
