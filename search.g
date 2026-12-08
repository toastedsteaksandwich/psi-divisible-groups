Psi := G -> Sum(Elements(G), Order);

IsPsiDivisible := function(G, psi)
    return ForAll(ConjugacyClassesSubgroups(G),
        class -> psi mod Psi(Representative(class)) = 0);
end;

HasNoncommutingPairWitness := function(elements, psi)
    local x, y, H;
    for x in elements do
        for y in elements do
            if x * y <> y * x then
                H := Group([x, y]);
                if psi mod Psi(H) <> 0 then
                    return true;
                fi;
            fi;
        od;
    od;
    return false;
end;

pairCheckGroup := DirectProduct(SymmetricGroup(3), CyclicGroup(2));
if not IsPsiDivisible(CyclicGroup(6), Psi(CyclicGroup(6)))
        or IsPsiDivisible(SymmetricGroup(3), Psi(SymmetricGroup(3)))
        or not HasNoncommutingPairWitness(Elements(pairCheckGroup),
            Psi(pairCheckGroup)) then
    Error("self-check failed");
fi;

if not IsBound(MAX_ORDER) then
    MAX_ORDER := 255;
fi;
maxOrder := MAX_ORDER;

tested := 0;
cyclicSurvivors := 0;
pairSurvivors := 0;
hits := [];
cyclicPsi := List([1 .. maxOrder], n -> Psi(CyclicGroup(n)));

for n in [1 .. maxOrder] do
    if not SmallGroupsAvailable(n) then
        Error("Small Groups catalogue unavailable at order ", n);
    fi;
    for id in [1 .. NumberSmallGroups(n)] do
        G := SmallGroup(n, id);
        if not IsAbelian(G) then
            tested := tested + 1;
            elements := Elements(G);
            psi := Sum(elements, Order);
            cyclicFilterPass := true;
            for elementOrder in Set(List(elements, Order)) do
                if psi mod cyclicPsi[elementOrder] <> 0 then
                    cyclicFilterPass := false;
                    break;
                fi;
            od;
            if cyclicFilterPass then
                cyclicSurvivors := cyclicSurvivors + 1;
                pairFilterPass := not HasNoncommutingPairWitness(elements, psi);
                if pairFilterPass then
                    pairSurvivors := pairSurvivors + 1;
                fi;
                if pairFilterPass and IsPsiDivisible(G, psi) then
                    Add(hits, [n, id, psi]);
                fi;
            fi;
        fi;
    od;
od;

Print("gap=", GAPInfo.Version, "\n");
Print("max_order=", maxOrder, "\n");
Print("nonabelian_groups_tested=", tested, "\n");
Print("cyclic_subgroup_filter_survivors=", cyclicSurvivors, "\n");
Print("noncommuting_pair_filter_survivors=", pairSurvivors, "\n");
Print("psi_divisible_hits=", Length(hits), "\n");
for hit in hits do
    Print("hit=SmallGroup(", hit[1], ",", hit[2], ") psi=", hit[3], "\n");
od;
