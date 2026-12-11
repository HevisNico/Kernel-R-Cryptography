# Kernel-R — incrément 07 : frontière exacte à deux directions, projection et régularisation

11 décembre 2026. **Note pour arbitrage ; aucune résolution de P contre NP.** Cet incrément répond à l'indication de Nicolas sur la NP-complétude à diagonale identité avec deux directions nilpotentes. Il reprend les résultats des incréments 05 et 06, vérifie indépendamment la réduction au moyen de gadgets explicites, et donne deux améliorations algorithmiques déterministes. Les arguments généraux sont sur papier. Le vérificateur joint a été exécuté. Aucun commit ni compilation Lean.

## 0. Cadre précis et distinction des problèmes

K=F₄, G=SL₂(K)≅A₅ ; H est un hôte de triples ordonnés sur des sommets distincts, et le mot Y prescrit le produit de chaque triple. On considère le système des quinze identités locales des incréments 02–05 : trois déterminants et les douze coordonnées de

    A_a A_b + B_a B_b = Y_j adj(A_c),
    A_b A_c + B_b B_c = adj(A_a) Y_j,
    A_c Y_j⁻¹ A_a + B_c Y_j⁻¹ B_a = adj(A_b),
    det(A_i) + det(B_i) = 1.

Pour une matrice normalisée X=aaᵀ+bbᵀ, avec a₀=1 et b₀=0, les blocs de a,b sont A_i,B_i. La diagonale identité signifie que d=a+b a pour bloc I à chaque sommet, et d₀=1. Dans ce cas B_i=C_i et A_i=I+C_i. La faisabilité impose tr(C_i)=0. L'incrément 05, §2, donne exactement les conditions suivantes pour les cibles considérées ici :

- Y_j=I : C_a+C_b+C_c=0.
- Y_j=I+N avec N²=0, N≠0 : C_a,C_b,C_c appartiennent à K N et leur somme est N.

Un « bon certificat à diagonale identité » désigne une matrice faisable de rang ≤2 dont les listes {A_i+λ B_i : λ∈K, det=1} contiennent un témoin global. L'incrément 05, théorèmes 2–3, établit l'équivalence avec l'existence de corrections C_i satisfaisant les relations ci-dessus et toutes nilpotentes, zéro compris. En effet, si trois nilpotents de trace nulle ont somme nulle, les non nuls ont la même direction ; les produits croisés sont alors nuls. Une ligne à cible involutive impose déjà cette direction. Ainsi U_i=I+C_i est un témoin et est dans la liste du certificat correspondant. Dans le sens réciproque, tout témoin des listes donne des corrections nilpotentes ; sur une ligne à cible I les trois involutions ou identités ont produit I, donc commutent et ont même direction quand elles sont non triviales. Sur une ligne involutive, les corrections du certificat initial sont déjà dans la direction du résidu, et le produit impose leur somme.

Nous fixons **la diagonale de tous les certificats recherchés**, pas la première colonne ni l'espace des colonnes de X₀ fourni. Un rejet de la diagonale identité ne rejette pas en général la satisfaisabilité de l'instance de groupe sans cette restriction. Les résultats d'ici ne doivent donc pas être présentés comme une nouvelle réduction SAT à la seule appartenance à Im F_H, ni comme une preuve de P≠NP.

Posons les deux directions fixes

    R = E₁₂,    B = E₂₁.

Toutes les cibles utilisées dans la réduction sont I, I+R ou I+B, avec le coefficient 1. Les matrices et le certificat fourni seront même définis sur F₂⊂F₄.

## 1. Réduction exacte à deux espaces affines binaires

Une correction nilpotente non nulle appartient à une direction unique de P¹(K). Pour un bon certificat, encoder les corrections par le relèvement sur cinq directions de l'incrément 05. À diagonale identité, tous les transports sont l'identité. Dans une ligne de cible I, les encodages ont somme zéro ; dans une ligne de cible I+R (respectivement I+B), ils sont portés sur R (respectivement B) et leur somme vaut le vecteur de cette direction.

La projection sur les deux coordonnées R,B préserve exactement ces équations et la contrainte de support ≤1. En particulier, même si les cinq directions sont autorisées dans la définition du bon certificat, les trois autres directions ne sont jamais nécessaires pour les cibles de ce sous-problème. Cette projection ne doit pas être confondue avec une projection arbitraire des matrices nilpotentes dans sl₂ : elle est effectuée sur les encodages à cinq coordonnées, où elle supprime des coordonnées entières.

Dans les deux directions, une correction s'écrit C_v=r_v R+b_v B et det C_v=r_v b_v. Les équations sont donc deux systèmes linéaires indépendants

    M_R r = u,      M_B b = v,
    r_i b_i = 0 pour chaque i.                         (1)

Les matrices M_R et M_B comprennent les sommes d'incidence des triples, et les restrictions de coordonnées nulles aux lignes imposant l'autre direction. Par exemple une ligne de cible I+R impose r_a+r_b+r_c=1 et b_a=b_b=b_c=0 ; le cas bleu est symétrique. Une ligne de cible I impose la somme nulle dans les deux couleurs.

Pour les seconds membres binaires, l'existence d'une solution de (1) sur F₄ équivaut exactement à son existence sur F₂. En effet, choisir l'application F₂-linéaire p:F₄→F₂ définie par p(1)=1, p(ω)=0. Appliquer p à chaque coordonnée des deux vecteurs préserve les équations (tous les coefficients et seconds membres sont binaires) et n'agrandit pas les supports. Elle ne crée donc aucun conflit. Réciproquement, F₂⊂F₄. Il ne faut pas utiliser la trace F₄→F₂, qui envoie 1 sur 0.

L'argument vaut sur tout corps fini de caractéristique 2 en choisissant une forme F₂-linéaire fixant 1. En particulier, la dureté démontrée ci-dessous n'utilise pas la non-résolubilité d'A₅ : le même problème de certificat à diagonale identité est difficile sur SL₂(F₂)≅S₃. Cela ne contredit pas les algorithmes pour les hôtes aléatoires de S₃ du dépôt.

## 2. Un seul axe : la matrice fournie donne directement un témoin

**Théorème.** À diagonale identité, si toutes les cibles sont I ou I+tN pour une direction nilpotente fixe N≠0, t∈K, toute matrice de rang ≤2 faisable X₀ suffit à reconstruire un vrai témoin dans les listes d'un bon certificat de même diagonale, sans élimination de Gauss.

Preuve. Lire les corrections C_v à partir de la première colonne de X₀ : b=X₀e₀+d. Elles sont de trace nulle. Choisir une projection K-linéaire P:sl₂(K)→K N qui fixe K N (une forme linéaire f avec f(N)=1 donne P(C)=f(C)N). Remplacer C_v par P(C_v). Sur les lignes de cible I, la somme nulle est préservée. Sur les autres lignes, les corrections initiales sont déjà dans K N et leur somme est tN ; elles ne changent donc pas. Les corrections projetées sont nilpotentes, et leurs produits deux à deux sont nuls. Les lettres U_v=I+P(C_v) sont dans G et vérifient exactement toutes les équations publiques. Elles donnent un bon certificat par la construction de Newton.

Si une cible n'est pas I, au moins une correction est non nulle, donc le nouveau certificat a rang exactement deux. Si toutes les cibles sont I, le témoin constant I convient. La projection peut alors donner un certificat de rang un ; l'existence d'un bon certificat de rang exactement deux à cette même diagonale n'est pas revendiquée dans ce cas. Pour la reconstruction, le rang un est accepté. ∎

Le calcul est linéaire en n+m à partir de la première colonne et du mot public, avec une représentation factorisée ou accès direct aux coefficients ; lire une matrice dense explicite et vérifier son format peut coûter O(n²). En l'absence de X₀, Gauss suffit pour trouver une solution du système à un axe s'il en existe une. Cette amélioration complète l'indication de Nicolas : aucune petite nullité n'est requise.

## 3. Deux axes : réduction 3-SAT indépendante

**Théorème.** Le problème suivant est NP-complet : sur un hôte simple, 3-uniforme, 4-régulier, avec toutes les cibles parmi I,I+R,I+B, et une matrice X₀ normalisée faisable de rang exactement deux à diagonale identité fournie, décider s'il existe un bon certificat à cette même diagonale. On peut exiger que le nouveau certificat soit de rang exactement deux. Les entrées de X₀ peuvent être toutes binaires.

Nous donnons une réduction explicite, sans utiliser le dossier de régularisation non joint par Nicolas. Chaque variable de l'instance est une correction codée rouge, bleu, zéro (et pour la relaxation linéaire seulement, rouge+bleu). Les trois types de triples sont ceux de §1. Toutes les valeurs de la construction sont binaires, ce qui signifie coefficients 0 ou 1 devant R et B, pas que les matrices correctives sont toutes inversibles.

### 3.1. Gadgets élémentaires

**Zéro forcé.** Introduire un sommet o et quatre sommets frais r₁,r₂,b₁,b₂. Poser les deux triples

    (o,r₁,r₂) : I+R,
    (o,b₁,b₂) : I+B.

Le premier force o à être rouge ou nul, le second bleu ou nul. Donc o=0 même dans la relaxation. Il existe une extension explicite : r₁=R,r₂=0,b₁=B,b₂=0.

**Variable booléenne.** Pour chaque x_i, deux sommets p_i,q_i. Avec le zéro forcé o, poser

    (p_i,q_i,o) : I+R.

Les deux sommets sont rouges ou nuls et leurs coefficients ont somme 1. Sur F₂ ils encodent exactement les indicateurs de fausseté des deux littéraux : p_i=(1-x_i)R, q_i=x_i R.

**Clause.** Pour une clause de trois littéraux ℓ₁,ℓ₂,ℓ₃, introduire trois sommets de choix b₁,b₂,b₃ et trois sommets frais h₁,h₂,h₃. Soit r_{ℓ_i} le sommet p_k ou q_k associé au littéral. Ajouter

    (b₁,b₂,b₃) : I+B,
    (r_{ℓ_i},b_i,h_i) : I,  pour i=1,2,3.

La première ligne force au moins un choix bleu (parité impaire). Les trois autres imposent h_i=r_{ℓ_i}+b_i. La condition de nilpotence à h_i interdit exactement le conflit r_{ℓ_i}=R et b_i=B. Par conséquent, chaque choix bleu est associé à un littéral vrai. La projection binaire de §1 justifie aussi ce raisonnement si une solution initiale utilise ω et ω² ou les autres directions.

### 3.2. Correction et certificat fourni

Si la formule est satisfaisable, choisir les p_i,q_i selon une affectation satisfaisante. Dans chaque clause choisir un seul littéral vrai, mettre son sommet b_i à B et les deux autres à zéro, et prendre h_i=r_{ℓ_i}+b_i. Chaque correction est nilpotente, tous les triples vérifiés. Inversement, toute solution à support ≤1 donne, après les projections de §1, une affectation booléenne satisfaisante : au moins un littéral de chaque clause est choisi et vrai.

**Sans connaître la satisfaisabilité**, choisir x_i=0 pour tous i, choisir le premier littéral de chaque clause, et calculer h_i par la somme rouge+bleu. Ce calcul satisfait toutes les équations linéaires ; il est permis que certains h_i valent R+B, qui a trace nulle mais n'est pas nilpotent. C'est une relaxation, pas un vrai témoin. Les affectations des gadgets de zéro sont explicites. Définir d=(1,I,...,I), b=(0,C₁,...,C_n) en vectorisant les blocs, et

    X₀ = ddᵀ + dbᵀ + bdᵀ.

On retrouve X₀=(d+b)(d+b)ᵀ+bbᵀ. Il est symétrique, X₀₀=1, sa diagonale est d_i², et il a rang exactement deux car b≠0 (il existe une ligne de cible I+R ou I+B dans le gadget de zéro) et b₀=0,d₀=1. Les relations linéaires vérifiées impliquent les quinze identités de faisabilité par le théorème 1 de l'incrément 05 (ou par substitution directe A_i=I+C_i, B_i=C_i). Tout ceci se calcule en temps polynomial, y compris l'écriture explicite de la matrice dense. Le certificat peut être fourni sur les instances NON également.

La réduction reste correcte si des littéraux répétés apparaissent dans une clause : les sommets de choix et h sont frais et distincts. On peut de toute façon partir de 3-SAT à trois variables distinctes par clause. Tous les triples ont trois sommets distincts.

### 3.3. Réduction du degré, préservant les deux types de solutions

Le gadget initial peut avoir des sommets de degré élevé (notamment o). Pour chaque sommet v, remplacer chacune de ses occurrences par un sommet frais v₁,...,v_d. Imposer les égalités successives v_i=v_{i+1} au moyen de triples (v_i,v_{i+1},o_i) de cible I, avec un o_i forcé à zéro par le gadget du §3.1, et des auxiliaires frais pour chaque i.

Ces égalités sont nécessaires dans la relaxation linéaire autant que pour les solutions nilpotentes. Une solution initiale se prolonge en copiant chaque correction et en prenant les extensions explicites des zéros. Réciproquement, les copies sont égales et redonnent une solution initiale. Chaque copie d'occurrence a degré au plus trois (une occurrence originale, deux égalités) ; chaque nouveau zéro a degré trois ; les quatre auxiliaires de chaque zéro ont degré un. Le nombre de sommets et triples reste linéaire dans la taille du gadget initial. Les supports de triples sont distincts : occurrences et zéros/auxiliaires des chaînes sont frais.

### 3.4. Régularisation à degré quatre

Soit J le nouvel hôte de degré au plus trois, sur N sommets. Faire quatre copies disjointes J^(1),...,J^(4). Pour chaque sommet v de J de degré d_v, et pour chacune de ses 4-d_v places manquantes, introduire une paire fraîche p,q et les quatre triples

    (v^(k),p,q) : I,  k=1,2,3,4.

Chaque copie de v atteint le degré quatre et chaque sommet p,q a degré quatre. Les supports sont distincts ; les paires fraîches ne sont partagées qu'entre ces quatre triples. Chaque triple a trois variables distinctes. Si J admet une solution (nilpotente ou relaxée), donner la même correction aux quatre copies et choisir p=C_v, q=0. Les quatre nouvelles lignes ont somme nulle et, dans le cas nilpotent, toutes les corrections restent nilpotentes. Inversement, restreindre à une copie de J donne une solution du problème correspondant avant la régularisation. Les quatre copies de v sont d'ailleurs contraintes égales, puisque v^(k)+p+q=0. Les cibles nouvelles sont toutes I. Le certificat fourni se prolonge explicitement par la même procédure ; son rang deux est conservé.

Le nombre de sommets et de triples est linéaire dans celui de J. Ceci achève la réduction générale, avec simplicité et 4-régularité. Le problème est dans NP : la correction nilpotente globale est un témoin de taille O(n), et les identités de faisabilité ainsi que le rang de X₀ fourni sont vérifiables en temps polynomial. Puisqu'une cible non triviale est toujours présente, une solution nilpotente produit nécessairement un certificat de rang exactement deux. ∎

**Précision.** Le problème NP-complet ici est l'existence d'un bon certificat *à la diagonale imposée*. Nous ne démontrons pas que, sur une instance issue d'une formule insatisfaisable, il n'existe aucun témoin de groupe hors des listes de cette diagonale. La réduction n'est pas utilisée pour affirmer une nouvelle dureté de Im F_H sans la condition de diagonale.

## 4. Algorithme à deux axes : seule la petite nullité d'une couleur est nécessaire

À diagonale identité, résoudre séparément les deux systèmes de (1). S'ils sont inconsistants, rejeter. Sinon soient A_R,A_B leurs espaces affines, de dimensions k_R,k_B sur le corps de calcul. Énumérer tous les éléments de l'espace de plus petite dimension. Pour chaque r∈A_R (si k_R≤k_B), imposer b_i=0 pour i∈supp(r), puis résoudre par Gauss le système bleu augmenté. En cas de succès, r,b ont supports disjoints et donnent un vrai témoin. Si aucun r ne convient, rejeter. L'algorithme est exact : toute solution globale contient nécessairement un des r énumérés. Symétriquement si k_B<k_R.

Coût : O(q^{min(k_R,k_B)} poly(n+m)), q=|K|. Pour les cibles binaires, §1 permet de travailler sur F₂, donc O(2^{min(k_R,k_B)} poly(n+m)), avec les dimensions calculées sur F₂. Une nullité logarithmique d'une seule couleur suffit, même si l'autre a une nullité linéaire. Plus généralement, on peut fixer les valeurs d'une couleur candidate et tester sa compatibilité par une seule élimination, sans énumérer les solutions de la seconde couleur. Ce résultat ne traite pas la recherche d'une diagonale générale ni les transports qui mélangent les couleurs.

## 5. Pont quantitatif avec l'incrément 06 : pourquoi les hôtes construits échappent au théorème aléatoire

Dans la régularisation de §3.4, chaque paire p,q a exactement la même colonne dans la matrice d'incidence M de l'hôte final. Par conséquent e_p+e_q∈ker M sur tout corps de caractéristique deux. Les vecteurs ainsi obtenus pour les paires distinctes sont indépendants (supports disjoints).

Soit P le nombre de paires de régularisation. Comme le degré de J est au plus trois, P=Σ_v(4-d_v)≥N. Le nouvel hôte possède n=4N+2P sommets, donc P≥n/6. Ainsi

    dim ker M ≥ P ≥ n/6.

À diagonale identité, le relèvement homogène sur cinq directions de l'incrément 06 est constitué de cinq copies de M. Sa nullité est au moins 5P≥5n/6. De plus, les sommets p,q ne rencontrent que des lignes de cible I, donc les restrictions des lignes involutives ne détruisent aucun de ces vecteurs. Pour chacun des systèmes rouge et bleu, la nullité est elle-même au moins P. Ce sont des degrés de liberté artificiels, dus aux paires partagées ; leur présence n'est pas en elle-même une preuve de dureté de calcul. En particulier les supprimer par une autre régularisation pourrait modifier les paramètres algorithmiques.

Les paires {p,q} sont aussi de petits stopping sets : chaque ligne qui en rencontre un rencontre l'autre. Elles violent donc l'hypothèse de distance de l'incrément 06. La preuve de nullité uniformément bornée sur les bons hôtes aléatoires et la NP-complétude sur les hôtes construits ne se contredisent aucunement. Cette explication est déterministe et ne dépend pas d'une hypothèse P≠NP.

## 6. Contrôles effectués

Le script autonome `Kernel-R-increment-07-deux-directions-check.py` a été exécuté. Il contient les gadgets de §3, l'égalité d'occurrences et la régularisation, ainsi qu'un solveur binaire exact par énumération de l'espace affine de plus petite dimension et élimination de Gauss dans l'autre.

Il teste les 256 sous-ensembles des huit clauses de signe sur trois variables distinctes (255 satisfaisables et un insatisfaisable). Il compare le solveur sur le gadget initial à la recherche exhaustive des huit affectations de la formule. Pour **chaque** formule, il construit ensuite l'hôte régularisé, vérifie simplicité/degré et toutes les quinze identités locales du certificat fourni, y compris sur l'instance NON. Pour les 255 cas OUI, il construit séparément le témoin nilpotent, le prolonge sur le même hôte régularisé, et vérifie tous ses produits publics et identités. La correction de la réduction des cas NON après régularisation repose sur la preuve de restriction de §3, non sur une recherche exhaustive dans les grands hôtes.

Sortie réellement obtenue :

    256 formulas: 255 SAT, 1 UNSAT; disjoint binary solver agrees on all.
    All 256 supplied relaxations checked after regularization; 616448 total triples.
    Maximum regularized host: n=3294, m=4392.
    All SAT witnesses checked after regularization, including 15 local identities.
    Every regularized host simple, 4-regular; padding-pair count >= n/6.

Les matrices de rang deux sont vérifiées par leur factorisation et les identités locales, et non matérialisées en matrices denses pour chaque essai. Leur rang découle de b₀=0,d₀=1,b≠0. Les produits matriciels binaires sont calculés exactement ; ils coïncident avec ceux de F₄ sur le sous-corps F₂. Il s'agit de contrôles finis, distincts de la preuve générale. Pas de revendication d'originalité bibliographique ni de vérification Lean.

## 7. Conclusion et statut P contre NP

- L'indication de Nicolas est confirmée par une réduction indépendante complète au niveau des gadgets et de leur régularisation, sous les équivalences déterministes du cadre de l'incrément 05 (réexpliquées au §0).
- Avec un seul axe, la projection d'une matrice fournie donne directement un vrai vécu ; deux axes suffisent à la NP-complétude du choix de corrections nilpotentes à diagonale identité, même avec toutes les données dans F₂. Cette dureté n'est donc pas propre à A₅.
- Le bit ou le vécu demandé est calculable dès qu'une solution à supports disjoints est trouvée. Nous ne savons pas produire cette solution en temps polynomial général. La petite nullité d'une couleur suffit, et le théorème aléatoire de l'incrément 06 demeure applicable à son propre domaine. Rien ne permet d'étendre ce domaine aux hôtes de la réduction ici.
- Un algorithme polynomial résolvant le problème à deux directions de §3 sur toutes ses entrées donnerait P=NP. Une preuve qu'aucun algorithme polynomial ne le résout donnerait P≠NP. Nous ne possédons ni cet algorithme ni une telle borne. En particulier, un contre-exemple à l'arrondi d'une matrice donnée ne démontre pas une borne pour tous les algorithmes, et l'existence d'une bonne matrice ne donne pas sa construction.

**Références internes :** `Kernel-R-increment-05-diagonale-newton-et-cinq-directions.md`, §§1–5 ; `Kernel-R-increment-06-nullite-uniforme.md`, §§1–3 ; indication rouge/bleu fournie par Nicolas le 11 décembre 2026. Pas de nouvelle recherche bibliographique.
