function topple!(v,eta_b,i,j)
	z = max(eta_b[i,j]/2,0)
	N,M = size(v);
	isStable = true;
	if(z > 0)
		v[i,j]+=floor(z); 
		if(z == floor(z))
			eta_b[i,j] = 0;
		else
			eta_b[i,j] = 1
		end
		z = floor(z);
		if(j < M)
			zz = eta_b[i,j+1] + z; 
			if(zz > 1) isStable = false;  end; 
			eta_b[i,j+1]=zz;
		end
		if(i < N)
			zz = eta_b[i+1,j] + z;
			if(zz > 1) isStable = false;  end; 
			eta_b[i+1,j]=zz;
		end
	end
	return isStable;
end

function topple_tight!(eta_b,i,j)
	z = max(eta_b[i,j]/2,0)
	N,M = size(v);
	isStable = true;
	if(z > 0)
		if(z == floor(z))
			eta_b[i,j] = 0;
		else
			eta_b[i,j] = 1
		end
		z = floor(z);
		if(j < M)
			zz = eta_b[i,j+1] + z; 
			if(zz > 1) isStable = false;  end; 
			eta_b[i,j+1]=zz;
		end
		if(i < N)
			zz = eta_b[i+1,j] + z;
			if(zz > 1) isStable = false;  end; 
			eta_b[i+1,j]=zz;
		end
	end
	return isStable;
end


function fastStabilize_oriented!(v,eta_b)
	N,M = size(eta_b)

	while(true)
		isStable = true; 

		for ii in 1:N
			x = topple!(v,eta_b,ii,ii);
			isStable = isStable*x;


			for i in (ii+1):N
				x = topple!(v,eta_b,i,ii)
				isStable = isStable*x; 
				x = topple!(v,eta_b,ii,i)
				isStable = isStable*x;
			end
		end


		if(isStable)
			return v, eta_b;
		end

	end
end


function fastStabilize_oriented_tight!(eta_b)
	N,M = size(eta_b)

	while(true)

		for ii in 1:N
			x = topple_tight!(eta_b,ii,ii);


			for i in (ii+1):N
				topple_tight!(eta_b,i,ii)
				topple_tight!(eta_b,ii,i)
			end
		end


		return eta_b

	end
end



function slowStabilize_oriented!(v,eta_b)
	while(true)
		rows,cols = findn(eta_b.>1)
		if(length(rows) == 0) 
			break; 
		end;
		for i in 1:length(rows)
			row,col = rows[i],cols[i];
			z = floor(eta_b[row,col]/2);
			v[row,col]+=z
			eta_b[row,col] = eta_b[row,col] - 2*z; 
			if(row < N) 
				eta_b[row+1,col]+=z
			end
			if(col < N)
				eta_b[row,col+1]+=z
			end
		end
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



N = 5000; 
p = 0.25
eta_b = ones(N,N) + 1*(rand(N,N).>p);
@time fastStabilize_oriented_tight!(eta_b)

close("all");
z = averageOverBoxes(eta_b,Int(round(N/300)));
imshow(z)
figure()
plt[:hist](z[:])


