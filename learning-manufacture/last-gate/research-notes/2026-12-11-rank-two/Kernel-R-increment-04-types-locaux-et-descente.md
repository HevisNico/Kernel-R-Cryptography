# Kernel-R — incrément 04 : algèbres locales, descente et obstruction aux déplacements locaux

11 décembre 2026. **Note pour arbitrage. Aucun résultat de séparation ou d'égalité de P et NP.**

Objet : attaquer la transformation de rang deux de l'incrément 03. Les deux nouveaux lemmes locaux sont des preuves algébriques, sans hypothèse d'origine extensionnelle de X. Les deux contre-exemples sont contrôlés par `A5-rank2-types-check.py`, exécuté dans cette passe. Aucun commit ni nouvelle formalisation Lean.

## 0. Notations et dépendances

K=F₄, ω²+ω+1=0, G=SL₂(K). Une matrice symétrique normalisée X de rang au plus 2 se décompose en X=aaᵀ+bbᵀ, avec a₀=1 et b₀=0 ; le cas de rang 1 est b=0. Les blocs 2×2 sont A_v,B_v. On utilise les quinze identités locales de l'incrément 02, pour un triple (1,2,3) de cible Y :

    det A_i+det B_i=1,
    A₁A₂+B₁B₂=Y adj A₃,
    A₂A₃+B₂B₃=adj A₁ Y,
    A₃Y⁻¹A₁+B₃Y⁻¹B₁=adj A₂.

Le calcul de rang deux et des listes utilise les incréments 01 et 02 ; la question de transformation uniforme est définie dans l'incrément 03. Le corollaire de réparation emploie la rigidité robuste plantée arbitré par l'équipe, avec ses vraies constantes asymptotiques et la fenêtre de correction du décodeur. Aucune hypothèse de rigidité mixte dans les lemmes principaux.

### Jauge locale

Pour L₀=I et L₁,L₂,L₃∈G, remplacer A_i,B_i par L_{i−1} A_i L_i⁻¹,L_{i−1} B_i L_i⁻¹ et Y par Y L₃⁻¹. Ceci préserve toutes les identités, les déterminants des blocs et l'existence de paramètres locaux λ_i. Vérification directe, adj étant linéaire et adj(PQ)=adj(Q)adj(P). Ainsi on peut prendre Y'=I avec L₁=L₂=I,L₃=Y. Si tous les A_i sont inversibles de déterminant 1, on peut au contraire les normaliser simultanément à I en prenant L_i=A₁⋯A_i.

## 1. Théorème : un bloc B inversible force une véritable algèbre locale

Supposons B₁ inversible, après la jauge de cible I et, au besoin, rotation cyclique des trois identités. Posons d₁=det B₁, p₁=det(A₁+B₁)+det A₁+det B₁ (polarisation),

    s=p₁/d₁=tr(B₁⁻¹ A₁),
    R_s=K[t]/(t²+st+1), W_i=A_i+tB_i.

Le rapport s est invariant par la jauge (ou directement B'⁻¹A' est conjuguée à B⁻¹A). Alors **det W_i=1 pour chaque i et W₁W₂W₃=I dans R_s**. En transportant par la jauge inverse, le produit est Y dans les coordonnées originales.

Preuve. Dans R_s, t²=1+st. Le coefficient constant de det W_i est 1. Son coefficient de t est e_i=p_i+s det B_i. Par choix de s, e₁=0 : W₁ est inversible, d'inverse adj W₁. Le coefficient constant de W₁W₂ est adj A₃. Écrivons W₁W₂=adj A₃+tE. En prenant le coefficient constant de adj W₁(W₁W₂)=W₂,

    adj A₁ adj A₃ + adj B₁ E = A₂.

L'adjointe de la troisième identité locale (cible I) donne

    adj A₁ adj A₃ + adj B₁ adj B₃ = A₂.

Puisque adj B₁ est inversible, E=adj B₃. Ainsi W₁W₂=adj W₃. En prenant l'adjointe, W₃=adj W₂ adj W₁. Donc

    W₂W₃=det(W₂) adj W₁=(1+te₂)(adj A₁+t adj B₁).

Son coefficient constant est adj A₁+e₂ adj B₁. La deuxième identité impose que ce coefficient soit adj A₁, donc e₂=0. On déduit det W₃=1 de W₁W₂=adj W₃ (pour 2×2, det adj W₃=det W₃). Ceci prouve aussi W₁W₂W₃=I. L'argument ne divise que par det B₁ dans K et ne suppose pas R_s intègre. ∎

Conséquences locales :

- Pour tout i avec det B_i≠0, le coefficient s_i=tr(B_i⁻¹A_i) est exactement s. Un bloc B_i singulier sur cette contrainte a p_i=0.
- R₀ est l'algèbre des nombres duaux K[ε]/ε² (ε=t+1) ; R₁≅K×K, car les racines sont ω,ω² distinctes ; R_ω et R_{ω²} sont des corps isomorphes à F₁₆ (les deux polynômes sont irréductibles).
- Pour det B_i≠0, la condition de déterminant de la liste de l'incrément 02 est λ²+sλ+1=0. Type 0 : seul λ=1 ; type 1 : λ=ω ou ω² ; types ω,ω² : liste vide. Pour det B_i=0 sur une contrainte à bloc inversible, tous les λ∈K donnent det=1 (les matrices peuvent être identiques si B_i=0).
- Dans le graphe des sommets à B inversible, reliant ceux qui partagent une contrainte, le type s est constant sur les composantes. Les sommets singuliers peuvent être incidents à plusieurs types.
- Sur une contrainte de type 0 ou 1, le choix d'une même racine λ du polynôme pour les trois blocs donne une solution locale sur K (évaluation R_s→K). Sur une contrainte de type irréductible, le choix de t donne une solution extensionnelle mais il n'y a pas de choix dans les listes de ses blocs inversibles.

Cette preuve remplace pour ces contraintes le simple test d'origine extensionnelle de l'incrément 01 par une nécessité algébrique locale. Elle n'implique pas qu'il existe un s global.

## 2. Théorème : descente inconditionnelle sur les triples entièrement singuliers

Si det B₁=det B₂=det B₃=0, **A₁A₂A₃=Y**. Ceci ne suppose pas qu'un point de l'extension existe, et renforce l'incrément 02, §3.

Preuve. Les trois A_i ont déterminant 1. Normalisons-les simultanément à I par la jauge, et notons D=Y(A₁A₂A₃)⁻¹ la nouvelle cible, C_i les blocs B transformés. Les C_i sont singuliers. Les identités deviennent

    C₁C₂=C₂C₃=D+I=N,
    C₃D⁻¹C₁=I+D⁻¹.

Si D≠I, N est non nul de rang 1. Comme det D=1, det(D+I)=tr D en caractéristique deux, donc tr D=0. Cayley–Hamilton donne D²=I et N²=0. La troisième identité a donc membre droit N. Des produits C₁C₂=N et C₂C₃=N on déduit que C₂ et C₃ ont rang 1, que ker C₂=ker N et im C₂=im N. Le produit C₃D⁻¹C₁=N impose im C₃=im N. Puisque N²=0 et rang N=1, im N=ker N. Il en résulte C₂C₃=0, en contradiction avec C₂C₃=N≠0. D=I, d'où l'assertion. ∎

Pour tout X faisable de rang au plus deux, soit S={v:det B_v≠0}. Former une proposition w_v=A_v hors S, et w_v=I sur S. Elle appartient à G^n et satisfait toutes les équations disjointes de S. Sur un hôte 4-régulier, au plus 4|S| violations. Algorithme polynomial en la taille de X. En particulier, S vide implique une inversion exacte, sans appel à ROUND ni test extensionnel.

**Pont robuste.** Sur les bons hôtes et pour les témoins non exceptionnels du résultat de rigidité robuste arbitré, si t, le nombre effectif de violations de w, est ≤αm, alors d(w,z)≤2t/3. Si cette distance est dans le rayon de correction du décodeur par référence de la PR #55, celui-ci termine. Il suffit par exemple que 4|S| soit au-dessous des deux budgets nécessaires. Le calcul de S ne dépend pas du témoin. Ce résultat porte sur un X déjà fourni ; il ne construit pas un X à petit S à partir de Y seul.

## 3. Obstruction globale même en l'absence de listes vides

Les types peuvent réellement se contredire. Poser I identité, O zéro, N=E₁₂. Deux motifs de cible I, partageant la troisième variable de bloc (I,N) :

    type 0 : A=(O,N,I), B=(I,I,N),
    type 1 : A=(diag(1,0), [[0,1],[0,1]], I),
             B=(I, [[1,1],[0,1]], N).

Ils satisfont les quinze identités (vérification directe ou par le programme joint). Le premier a comme relation locale exacte des paramètres {(1,1,1)} : les deux premiers paramètres doivent être 1 par les déterminants, et leur produit impose le troisième. Le second a comme relation {(ω,ω,ω),(ω²,ω²,ω²)} : les déterminants des deux premiers imposent les deux racines de t²+t+1 ; en comparant la diagonale du produit, les deux choix doivent coïncider, et le terme hors diagonale fixe le troisième au même paramètre. Le programme teste exactement les 64 choix pour chacun. Les trois listes de chaque motif sont non vides et les deux relations sont affines. Pourtant les deux motifs imposent des ensembles disjoints de paramètres au sommet partagé. L'instance d'origine est satisfaisable (tout I).

Hôte simple 4-régulier explicite : quatre centres c_0,...,c_3, quatre sommets a_{s,i}, quatre sommets b_{s,j} pour s,i,j∈{0,1}. Pour chaque s,i,j,k∈{0,1}, une contrainte (a_{s,i},b_{s,j},c_{(2i+j+k) mod 4}) de cible I. Les 16 supports sont distincts, chaque sommet a degré 4. Donner aux a et b les blocs des deux motifs selon s, et aux c le bloc partagé (I,N). Le X=aaᵀ+bbᵀ (avec a₀=1,b₀=0) a rang exactement deux. Chaque liste et chaque relation locale est non vide, mais aucun choix global dans le produit des listes n'est possible. Le programme joint vérifie la régularité, la simplicité, les identités locales et l'incompatibilité sur chacun des quatre centres.

Ceci ne contredit pas ROUND : Gauss détecte effectivement l'inconsistance. Cela réfute l'espoir que vérifier la non-vacuité de toutes les listes, voire de toutes les relations locales, suffise à garantir l'arrondi sur une instance YES. Ce contre-exemple est construit et ne revendique aucune fréquence sur la loi plantée.

## 4. Obstruction à une descente conservant le rang par petits déplacements

Lemme. Soient (A,B) et (A',B') deux couples canoniques de matrices faisables normalisées de rang ≤2 pour le même mot Y. Soit D l'ensemble de sommets où le couple de blocs diffère. Si une contrainte rencontre D exactement en v, et si au moins un de ses deux autres blocs B est inversible, alors contradiction.

Preuve. Une des trois identités bilinéaires ne contient le bloc de v qu'au membre droit, via l'adjointe et une multiplication par Y ou Y⁻¹. Les deux autres couples de blocs n'ayant pas changé, A'_v=A_v. Dans l'une des deux autres identités, soustraire l'ancienne de la nouvelle ; il reste un produit de B'_v+B_v avec un bloc voisin inversible, éventuellement séparés par Y⁻¹. Le produit est nul, donc B'_v=B_v. ∎

Supposons tous les B_v inversibles au point de départ. Sur un hôte dont chaque ensemble non vide D de taille ≤κn est rencontré exactement une fois par au moins une contrainte (par exemple l'expansion 11/4 de la rigidité robuste implique ceci), toute autre matrice faisable normalisée de rang ≤2 diffère du point initial sur **plus de κn blocs canoniques**. Il n'existe aucun premier pas faisable de rang ≤2 modifiant o(n) blocs. Ce n'est pas une borne sur le nombre d'opérations d'un algorithme général : un changement global, ou une montée temporaire de rang, reste autorisé.

Point initial explicite, sur n'importe quel hôte à triples distincts, pour Y_j=I partout :

    A=[[0,0],[ω,1]], B=[[0,1],[1,0]] à chaque sommet.

Dans R_ω, W=A+tB a déterminant t(ω+t)=1 et trace 1. Cayley–Hamilton donne W²+W+I=0, donc W³=I. La projection sur le coefficient constant donne X faisable pour les quinze identités. Ou vérifier directement det A+det B=1 et A²+B²=adj A. Tous les B sont inversibles, et les listes sont vides puisque λ²+ωλ+1 est irréductible sur K. Le témoin I partout existe, donc le rang un est possible. Sur un hôte expansif, il est séparé du point initial par la distance de blocs précédente. Le mot Y=I est exceptionnel : aucune contradiction avec la rigidité robuste pour les témoins typiques, ni avec un algorithme qui reconnaîtrait I immédiatement.

## 5. Bilan et statut de la question D

- Deux résultats positifs, déterministes : classification locale exacte en algèbres quadratiques dès qu'un bloc B est inversible ; descente directe sur les contraintes dont tous les blocs B sont singuliers. Ils ne nécessitent ni énumération, ni extension fournie, ni hypothèse d'hôte. Ils donnent un nouvel algorithme d'approximation à partir d'une matrice déjà faisable, lorsque peu de blocs B sont inversibles.
- Deux obstacles explicites à des transformations de rang deux : incompatibilité globale de types malgré toutes les listes locales non vides ; isolement dans le graphe des modifications de petits ensembles de blocs. Ils ne réfutent ni une transformation globale, ni une méthode utilisant temporairement un rang supérieur, ni une approche complètement différente.
- Aucun algorithme uniforme produisant à partir d'un X₀ fourni un X utile ou assez peu de blocs inversibles sur toutes les instances YES n'est démontré. Sur les hôtes construits de la réduction de Nicolas, une telle méthode (avec vérification) pourrait donner P=NP, sous réserve d'arbitrage de la réduction complète. Une borne sur des déplacements locaux ne prouve en rien P≠NP.

Contrôle exact effectivement exécuté : `A5-rank2-types-check.py`. Les deux preuves algébriques sont sur papier. Le dépôt et les modules Lean n'ont pas été modifiés. Le résultat de NP-complétude avec rang deux fourni, annoncé par Nicolas, n'a pas été intégralement revérifié ici.
