# Kernel-R — incrément 06 : nullité uniforme du relèvement et test polynomial de toute diagonale

11 décembre 2026. **Preuve sur papier, sous le modèle aléatoire du dépôt. Aucun résultat de résolution de P contre NP.** Cet incrément ferme la condition de petite nullité de l'incrément 05 sur les bons hôtes aléatoires, simultanément pour toutes les diagonales dans A₅, même adversariales. Il ne choisit pas la diagonale et ne s'applique pas automatiquement aux hôtes construits de la réduction SAT à rang deux fourni.

## 1. Cadre précis

K = F₄, G = SL₂(K), |G| = 60. H est un hôte de n sommets, m = 4n/3 triples ordonnés, tiré par le modèle de configuration 4-régulier et conditionné à la simplicité. Chaque triple a trois variables distinctes. La convention de produit est celle de HOST-MAP : F_H(z)_j = z_a z_b z_c. On fixe κ > 0 tel qu'avec haute probabilité aucun ensemble non vide d'au plus κn variables ne soit un stopping set (ensemble que chaque contrainte rencontre soit zéro fois, soit au moins deux fois). Par exemple κ = 1/100 suffit par le comptage de §1.13, sans utiliser la valeur numérique du seuil de §1.7. On peut aussi lire les théorèmes ci-dessous sur l'événement d'absence de petits stopping sets.

D'après l'incrément 05, §4, W = K⁵ possède une base e_l indexée par les cinq droites de K², et une représentation monomiale R : G → GL(W). Elle satisfait πR(g) = Ad(g)π, où π(e_l) = N_l est un représentant non nul de la direction nilpotente l. Pour une diagonale D ∈ G^n, introduisons l'application linéaire

    L_{H,D} : W^n → W^m,
    (L_{H,D} ξ)_j = ξ_a + R(D_a) ξ_b + R(D_a D_b) ξ_c.       (1)

Les restrictions supplémentaires des résidus involutifs de l'incrément 05 ne figurent pas dans (1) : elles ne peuvent qu'abaisser la nullité du système complet. La définition ne dépend pas de Y.

## 2. Théorème de nullité uniformément bornée

Soient h = 4 ln 60 + 1, ε = exp(-2h/κ), M = ceil(1/ε), et t = 5M + 1. Toutes ces quantités sont des constantes fixées avant n.

**Théorème.** Avec probabilité 1-o(1) sur H, pour toutes les diagonales D ∈ G^n simultanément,

    dim_K ker L_{H,D} ≤ t-1 = 5M.                           (2)

Plus précisément, en modèle de configuration, la probabilité qu'il existe une diagonale de nullité ≥ t ET qu'il n'existe aucun stopping set non vide de taille ≤ κn est au plus exp(-n/3 + O_t(log n)). Le terme O_t(log n) est astronomique et dépend aussi de K et G, qui sont fixés. Il ne faut pas lire la borne comme utile aux tailles simulables. Le conditionnement à la simplicité ne change pas la conclusion asymptotique (probabilité de simplicité minorée par une constante dans ce modèle, comme dans §1.13).

### 2.1. Distance du noyau, pour toute diagonale

Si ξ ∈ ker L_{H,D} est non nul, son support de blocs S = {v : ξ_v ≠ 0} est un stopping set. En effet, sur un triple qui rencontrerait S une seule fois, le membre gauche de (1) serait un unique terme non nul transformé par une matrice inversible, donc non nul.

Par conséquent, sur un hôte sans petit stopping set, toute combinaison non nulle de vecteurs indépendants du noyau est non nulle sur plus de κn blocs. Cette propriété est uniforme en D, sans hypothèse sur les valeurs de D ou leur dépendance à H,Y.

### 2.2. Un type de grande dimension force une grande entropie

Supposons qu'une diagonale D possède t vecteurs indépendants ξ^(1),...,ξ^(t) dans le noyau. Pour chaque sommet, posons

    c_v = (D_v, ξ_v^(1), ..., ξ_v^(t)) ∈ A = G × W^t.

Soit ν la distribution empirique des c_v. L'alphabet A est fini, de taille 60·4^(5t), indépendant de n. Toutes les entropies ci-dessous sont naturelles.

Montrons H(ν) > h. Si H(ν) ≤ h, appelons lourds les atomes de masse ≥ ε. Il y en a au plus M. Les atomes légers ont une masse totale ≤ H(ν)/ln(1/ε) ≤ κ/2. Pour chaque type lourd, imposer à une combinaison Σ_i λ_i ξ^(i) de s'annuler sur ce type donne au plus cinq équations linéaires sur λ ∈ K^t. Puisque t > 5M, il existe une combinaison à coefficients non tous nuls s'annulant sur tous les types lourds. Les ξ^(i) étant indépendants, elle est non nulle et son support est de taille ≤ κn/2. Cela contredit §2.1. Donc H(ν) > 4 ln60 + 1.

### 2.3. Les contraintes imposent une borne entropique opposée

Regardons les couleurs c_v sur les trois positions d'une contrainte et leur type empirique Q sur A³. Notons Q_1,Q_2,Q_3 ses marginales. Puisque H est 4-régulier, (Q_1+Q_2+Q_3)/3 = ν.

Les triples admissibles sont ceux satisfaisant (1) pour chacun des t vecteurs. Ils peuvent se lire dans le produit semi-direct W^t ⋊ G :

    (x,g)(x',g') = (x + R(g)x', gg'),

avec action diagonale de R sur W^t (réordonner les deux composantes de c_v). Un triple admissible est exactement un produit dont la composante W^t est nulle ; la composante G reste libre. Pour deux couleurs fixées et la composante G de la troisième fixée, la partie W^t manquante est déterminée de manière unique. Ceci vaut pour chacune des trois positions : l'équation (1) est affine bijective en le bloc vectoriel manquant quand les trois G sont fixés.

Ainsi, pour tout choix de deux positions distinctes i,j,

    H(Q) ≤ H(Q_i) + H(Q_j) + ln60.

En moyennant les trois paires, puis par concavité de l'entropie :

    H(Q) ≤ (2/3) Σ_i H(Q_i) + ln60 ≤ 2H(ν) + ln60.         (3)

Cette borne ne nécessite pas que les positions aient la même marginale. La composante D est incluse dans l'alphabet, ce qui évite de supposer D aléatoire ou indépendante de l'hôte.

### 2.4. Premier moment sur les types, simultanément pour toutes les diagonales

Pour une affectation de couleurs c_v de type ν, les 4n demi-arêtes des sommets portent 4nν(c) couleurs c. L'appariement aléatoire aux 4n places ordonnées des m triples induit une séquence de couleurs uniforme parmi celles ayant ces multiplicités. Il y a au plus exp(nH(ν)) affectations de sommets de type ν. Le nombre de séquences de places de type Q est au plus exp(mH(Q)) et le nombre total de séquences de places est la multinomiale (4n)!/∏_c(4nν(c))!, au moins exp(4nH(ν) - O_A(log(n+1))). Par conséquent, l'espérance du nombre d'affectations de couleurs réalisant ν,Q est au plus

    exp[n((4/3)H(Q)-3H(ν)) + O_A(log(n+1))].

Par (3), l'exposant linéaire est au plus

    (4/3)ln60 - (1/3)H(ν).

Sur l'événement de §2.2, il est strictement inférieur à -1/3. Les nombres de types ν et Q sont polynomiaux en n pour cet alphabet fixé (leurs degrés dépendent de A). La somme sur tous les types de haute entropie et triples admissibles reste donc ≤ exp(-n/3+O_A(log(n+1))). Markov donne l'absence de tels coloriages avec haute probabilité. Tout contre-exemple à (2) sur un hôte sans petit stopping set aurait fourni un tel coloriage, en prenant t vecteurs indépendants. D'où (2). ∎

**Remarque de portée.** C'est le premier moment de familles de témoins de la PR #55, adapté à un noyau de matrices transportées. La dimension permet de choisir une combinaison linéaire annulant les types lourds plutôt que de rechercher deux témoins qui coïncident. Le comptage porte sur toutes les diagonales et toutes les familles indépendantes à la fois. Il n'y a pas de nouvelle union multiplicative par 60^n après (3).

## 3. Application : test et reconstruction polynomiaux pour toute diagonale D dans G

Sur les hôtes de (2), appliquer l'algorithme de l'incrément 05 :

1. Calculer T_j = Y_j(D_aD_bD_c)^(-1). Si un T_j n'est ni I ni une involution, rejeter cette diagonale.
2. Former (1) avec second membre 0 si T_j=I et l'encodage de T_j+I sinon ; ajouter les restrictions linéaires de direction pour les trois blocs des triples involutifs.
3. Éliminer par Gauss. En cas de consistance, calculer une solution particulière et une base du noyau ; sa dimension k est ≤ t-1.
4. Énumérer les 4^k solutions. Vérifier la condition de support ≤1 par bloc et reconstruire U_v=(I+πξ_v)D_v pour un point qui la satisfait. Vérifier toutes les contraintes originales. Si aucun point ne convient, rejeter D.

Les équivalences déterministes des théorèmes 2–3 de l'incrément 05 justifient ce test. Il renvoie un vrai témoin dès qu'un bon certificat à diagonale D existe, ou certifie qu'aucun bon certificat à cette diagonale ne convient. Le coût dense sur H 4-régulier est O(n³+4^(t-1)n²), donc polynomial avec un exposant uniforme. Les constantes sont gigantesques. Le même programme sans hypothèse probabiliste peut imposer une coupure à k > t-1 et signaler « hors garantie » pour conserver un temps polynomial sur toutes les entrées ; il ne faudrait pas confondre ce signal avec un rejet exact. La garantie de correction simultanée (2) dépend de l'hôte seulement et non des cibles Y, ni de l'existence ou de l'unicité d'un témoin.

Ce théorème lève la condition de rang observée empiriquement dans l'incrément 05 sur les hôtes aléatoires, et autorise un choix adaptatif de D. Il ne lève pas la condition de couverture. Il ne dit pas que la même constante s'applique aux hôtes construits NP-complets.

## 4. Le noyau n'est pas nécessairement nul

Il est important de ne pas renforcer (2) en rang plein pour tout D. Soit ω ∈ K* d'ordre trois et D_v=g=diag(ω,ω²) pour tout v. Pour la droite engendrée par le premier vecteur de base de K², prendre N=E_12. Alors g N g^(-1)=ω² N, donc R(g)e_l=ω² e_l. Le vecteur ξ_v=e_l constant appartient au noyau, puisque 1+ω²+ω=0. La deuxième droite donne indépendamment un autre vecteur constant du noyau. Donc, sur n'importe quel hôte de triples distincts, cette diagonale donne nullité ≥2. Aucun test numérique de rang plein sur des diagonales indépendantes n'aurait justifié une garantie universelle de rang plein.

## 5. Pont avec le vécu : combien de diagonales peuvent être bonnes ?

Fixons Y et notons N_Y=|F_H^{-1}(Y)|. D'après l'incrément 05, toute bonne diagonale D ∈ G^n admet un vrai témoin U avec, pour chaque v, U_v D_v^(-1) égal à I ou à une involution. Il y a exactement 16 éléments de ce type dans A₅ (I et les 15 involutions). Pour chaque U fixé, il y a donc au plus 16^n diagonales candidates. Par union sur les témoins,

    |{D ∈ G^n : D bonne}| / 60^n ≤ min(1,N_Y (4/15)^n).    (4)

Cette borne ne suppose pas de rang du relèvement. Elle est une borne supérieure : toutes ces diagonales candidates ne sont pas forcément bonnes. Si Y a un unique témoin, elle vaut (4/15)^n ; sous la borne uniforme de fibres de la PR #55, elle vaut au plus K₀(4/15)^n, pour une constante K₀. Elle ne s'étend pas sans argument à des diagonales qui ne sont pas dans G^n.

Un tirage uniforme indépendant de D, même répété un nombre polynomial de fois, a donc une probabilité exponentiellement petite de tomber sur une bonne diagonale lorsque la fibre est bornée. Cela n'exclut aucun algorithme adaptatif fondé sur les coefficients de X₀ et de Y. La question est bien de produire une bonne diagonale, pas de l'évaluer. L'arrondi à partir d'une bonne diagonale, sur les hôtes aléatoires, n'exige plus une conjecture de rang.

## 6. Statut et questions restantes

- Sur les bons hôtes aléatoires, on dispose maintenant d'un test polynomial exact à diagonale D ∈ G^n fixée, uniforme même si D dépend de (H,Y,X₀). La donnée auxiliaire X₀ n'est pas requise pour le test.
- L'existence d'une bonne diagonale dans G^n est immédiate si un témoin U existe : prendre D=U (rang un autorisé). Cela ne calcule pas D. Avec l'exigence de rang exactement deux, l'existence de l'incrément 03 ne garantit pas en général que la diagonale soit dans G^n pour le b choisi ; ce n'est pas nécessaire à l'objectif de reconstruire U. On peut d'ailleurs choisir B porté par un sommet avec B U_v^(-1) nilpotent non nul, ce qui préserve la nature G de la diagonale et la faisabilité du rang deux.
- Sur les hôtes construits, on n'a pas démontré (2), ni un algorithme de sélection de diagonale. Sur les hôtes aléatoires, (2) n'est pas un algorithme d'inversion : l'obstacle de sélection reste entier. Une réussite sur ces seuls hôtes ne donnerait pas P=NP. Une impossibilité uniforme pour tous les algorithmes d'inversion sur la distribution plantée pourrait donner P≠NP, mais rien de tel n'est démontré ici.
- Aucune borne contre P/poly, aucun algorithme SAT général, aucun commit ni nouvelle compilation Lean. Pas d'expérience numérique revendiquée pour ce théorème ; la preuve est analytique. Le statut des résultats antérieurs et des hypothèses d'hôte reste celui de leurs arbitrages.

Références internes : `Kernel-R-increment-05-diagonale-newton-et-cinq-directions.md` §§2–5 ; [PR #55](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/55), HOST-MAP §§1.13, 3.7 (petits stopping sets, premier moment sur types, joint count, fibres). Aucune nouvelle recherche bibliographique.
