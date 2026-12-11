# Kernel-R — incrément 05 : diagonale, Newton exact et relèvement sur cinq directions

11 décembre 2026. Note pour arbitrage. **Aucune résolution de P contre NP.** Ce document poursuit les incréments 02–04 et le retour de Nicolas : l'existence d'un bon certificat de rang deux ne fournit pas son calcul, et une diagonale fixée peut exclure le témoin. Nous isolons une nouvelle sous-tâche calculable, avec un critère exact, et non une garantie de construction de la bonne diagonale.

## 0. Cadre et conventions

K=F₄, G=SL₂(K)≅A₅. H est un hôte de triples ordonnés (distincts dans chaque contrainte), Y_j∈G. Une affectation U doit vérifier U₁U₂U₃=Y_j à chaque triple. Pour les matrices de moments X symétriques normalisées X₀₀=1, les quinze identités locales sont celles de l'incrément 02 : les trois déterminants et les douze coordonnées de

    A₁A₂+B₁B₂ = Y adj(A₃),
    A₂A₃+B₂B₃ = adj(A₁) Y,
    A₃ Y⁻¹ A₁+B₃ Y⁻¹ B₁ = adj(A₂),
    det(A_i)+det(B_i)=1,

lorsque X=aaᵀ+bbᵀ, a₀=1, b₀=0. Les blocs de a,b sont A_v,B_v. On accepte rang au plus deux : si le rang est un, le témoin est déjà disponible. La condition « rang exactement deux à diagonale fixée » est plus restrictive ; notre objectif est la reconstruction d'un témoin et non la production d'un rang exactement deux inutile. Toutes les preuves ci-dessous portent sur les quinze identités explicites, sans supposer que ce sont toutes les identités locales de degré deux, ni que l'hôte est aléatoire ou expansif.

Références internes : `Kernel-R-increment-02-arrondi-affine-rang2.md` (ROUND), `Kernel-R-increment-03-question-de-descente.md` (existence de bons certificats), `Kernel-R-increment-04-types-locaux-et-descente.md` (types locaux). Le résultat annoncé par Nicolas sur les hôtes construits avec rang deux fourni demeure soumis à son arbitrage ; il n'est pas nécessaire à nos théorèmes déterministes.

## 1. La diagonale encode exactement une linéarisation de Newton

Pour tout i, poser d_i=√X_ii (racine carrée unique dans K). Donc d₀=1. Pour toute X faisable de rang ≤2, sa décomposition canonique (complément de Schur) donne d=a+b. En caractéristique deux :

    X = ddᵀ + dbᵀ + bdᵀ,   b₀=0.                 (1)

Réciproquement, pour chaque b de première coordonnée nulle, (1) a la diagonale prescrite d_i² et est de rang ≤2, puisque X=(d+b)(d+b)ᵀ+bbᵀ. Son rang est deux si et seulement si b≠0, car d₀=1 et b₀=0 assurent l'indépendance dans ce cas. b est récupérable comme X_{:0}+d.

Pour tout polynôme F de degré ≤2 en les coordonnées hors 0, l'évaluation de sa linéarisation matricielle en X vaut exactement

    F(d) + dF_d(b),                              (2)

avec dF_d la différentielle formelle, la coordonnée 0 restant fixée. Preuve sur les monômes : un produit x_i x_j donne d_i d_j+d_i b_j+b_i d_j, une coordonnée x_i donne d_i+b_i, une constante ne change pas. Pour un carré la différentielle est nulle. Cela démontre aussi que l'ensemble des b compatibles avec une diagonale fixée est affine et calculable par Gauss. La diagonalisation n'est donc pas une solution du système : c'est un point à partir duquel son premier développement est consistant.

Pour la suite, hypothèse nouvelle **D_v∈G à chaque sommet**, où D_v est le bloc de d. C'est une restriction sur la diagonale, pas une conséquence générale de la faisabilité de rang deux. Poser C_v=B_v D_v⁻¹. La linéarisation du déterminant impose tr(C_v)=0. L'espace L=sl₂(K) des matrices de trace nulle est de dimension 3 sur K.

## 2. Classification exacte d'une équation à diagonale dans G

Pour une contrainte j=(v₁,v₂,v₃), écrire D_i=D_{v_i}, P₀=I, P_i=D₁⋯D_i et T=Y_j P₃⁻¹. Normaliser par M_i↦P_{i−1} M_i P_i⁻¹. Les blocs diagonaux deviennent I, la cible devient T, et les blocs correctifs deviennent

    C_i' = P_{i−1} C_{v_i} P_{i−1}⁻¹.

Les quinze identités, avec A_i'=I+C_i' et B_i'=C_i', deviennent tr(C_i')=0 et, en omettant les primes,

    I+C₁+C₂ = T(I+C₃),
    I+C₂+C₃ = (I+C₁)T,
    T⁻¹+C₃T⁻¹+T⁻¹C₁ = I+C₂.                    (3)

L'adjointe d'une matrice de trace nulle est elle-même en caractéristique deux. Le transport des identités est celui de l'incrément 02, §1.3, ici avec une diagonale pas nécessairement solution. Il ne faut pas substituer Y=I avant la normalisation.

**Théorème 1.** Les solutions de (3) dans L³ sont exactement :

- T=I : C₁+C₂+C₃=0, sans autre restriction.
- T≠I, T²=I : écrire N=T+I. Alors C_i=c_i N, c_i∈K, avec c₁+c₂+c₃=1.
- Toute autre valeur de T : aucune solution.

Preuve. Premier cas immédiat. Dans le deuxième, N²=0 et N≠0. De (3) on obtient

    N C₃ = C₁ N = C₃ N + N C₁,
    C₁+C₂+C₃=N+NC₃.

Conjuguer simultanément pour mettre N=E₁₂. Écrire C_i=[[a_i,b_i],[c_i,a_i]]. L'égalité NC₃=C₁N impose c₁=c₃=0 et a₁=a₃. Donc C₃N+NC₁=0 et NC₃=0, ce qui donne a₁=a₃=0. La seconde équation donne C₂=N+C₁+C₃. C'est exactement le cas annoncé, et la réciproque se vérifie dans (3).

Dans le dernier cas, tr(T)≠0, donc T a deux valeurs propres distinctes λ,λ⁻¹ dans une extension de K. On peut le diagonaliser simultanément avec le transport des C_i, en préservant leur trace. La première équation de (3), sur les deux diagonales, impose 1+a₃=0 puis a₁+a₂=1. La deuxième impose a₁=1, a₂+a₃=1, d'où a₂=0. La troisième exige alors T⁻¹=I en comparant les diagonales, contradiction. ∎

En particulier, **une diagonale dans G compatible avec un certificat de rang deux ne peut violer une contrainte que par un résidu involutif**. C'est nécessaire, et non suffisant globalement : les C_v doivent encore satisfaire toutes les équations transportées de (3). Cela se teste en temps polynomial par élimination sur 3n inconnues sur K.

Contrôle indépendant : le script `A5-diagonale-lift-check.py` énumère 60·64²=245 760 choix de T,C₁,C₃. La première équation fixe C₂ ; la trace et les deux autres équations sont vérifiées. 4 096 configurations faisables pour T=I, 240 au total pour les 15 involutions, zéro pour les autres cibles. Toutes correspondent exactement au théorème 1.

## 3. Bon certificat à diagonale fixée : équivalence avec corrections nilpotentes

Appelons « bon » un certificat de rang ≤2 si ses listes {A_v+λ B_v: λ∈K, det=1} contiennent un témoin global. Pour une diagonale D dans G, ces listes sont aussi {D_v+t B_v: t∈K, det=1}, avec t=λ+1. Comme tr(C_v)=0,

    det(D_v+t B_v)=1+t² det(C_v).

Donc une correction non nulle permettant une lettre du groupe est nilpotente. Plus précisément, si U_v est une lettre de la liste, E_v=U_v D_v⁻¹+I=t_v C_v vérifie E_v²=0 (Cayley–Hamilton), et tr E_v=det E_v=0. Cette observation est locale ; elle ne permet pas de choisir arbitrairement un U parmi les unions de listes obtenues en faisant varier b.

**Théorème 2.** Pour une diagonale D dans G, les conditions suivantes sont équivalentes :

(a) Il existe un bon certificat de rang ≤2 de diagonale d_i².

(b) Il existe une solution des équations linéaires du théorème 1 (après transport sur chaque triple) dont chaque C_v est nilpotent, zéro compris.

Preuve (a)⇒(b). Partir d'un bon certificat et d'un témoin U dans ses listes, et remplacer chaque C_v par E_v=t_v C_v. Dans les coordonnées normalisées de chaque triple, E_i'=P_{i−1} E_{v_i}P_{i−1}⁻¹ est nilpotent et le produit (I+E₁')(I+E₂')(I+E₃')=T. Si T≠I, le théorème 1 impose que les C_i' et donc les E_i' soient multiples de N. Leur produit donne exactement la somme N. Si T=I, les trois facteurs I+E_i' sont des involutions ou I. Le produit des deux premiers est l'inverse du troisième, qui est son propre inverse ; les deux premiers commutent. Deux nilpotents non nuls 2×2 qui commutent sont proportionnels (mettre le premier sous forme E₁₂ et calculer son centralisateur). Les trois E_i' sont donc alignés, zéros permis, et leur somme est nulle. Les corrections E satisfont ainsi les conditions linéaires du théorème 1 et sont toutes nilpotentes.

Preuve (b)⇒(a). Construire B_v=C_v D_v, puis le certificat (1). Il est faisable par le théorème 1. Pour un triple correct T=I, trois nilpotents dont la somme est nulle sont alignés : si C₁,C₂ sont non nuls non proportionnels, mettre C₁ sous forme E₁₂ ; le coefficient inférieur gauche de C₂ est non nul, donc det(C₁+C₂)=tr(C₁C₂)≠0, contredisant la nilpotence de C₃. Pour un triple incorrect, l'alignement est imposé par (3). Les produits croisés des trois nilpotents sont donc tous nuls, et le produit des I+C_i' est I+ΣC_i'=T. L'affectation U_v=(I+C_v)D_v=D_v+B_v est un vrai témoin, elle appartient aux listes. ∎

La preuve donne un moyen de sélectionner b parmi tous les b linéairement compatibles, **si** on sait choisir une solution avec les blocs nilpotents. Ce dernier problème, pris sans restriction, n'est pas de l'algèbre linéaire ordinaire.

## 4. Relèvement linéaire exact sur les cinq directions nilpotentes

Dans L=sl₂(K), il y a 64 éléments, dont exactement 16 nilpotents, zéro compris. Chaque nonzero nilpotent a im=ker une droite de K², et pour chacune des |P¹(K)|=5 droites il existe exactement 3 nilpotents non nuls associés (les multiples non nuls d'un représentant). Ainsi, choisir une correction nilpotente revient à choisir au plus une direction parmi cinq et un scalaire de K.

Soit W=K⁵, base e_ℓ indexée par les cinq droites, et pour chacune choisir N_ℓ≠0 de carré nul. Définir π:W→L par π(e_ℓ)=N_ℓ. La conjugaison par g∈G envoie N_ℓ sur c(g,ℓ)N_{gℓ} avec c(g,ℓ)∈K* unique. Il existe donc une représentation monomiale exacte

    R(g)e_ℓ=c(g,ℓ)e_{gℓ},   π R(g)=Ad(g)π.

On introduit ξ_v∈W pour chaque sommet. Une correction nilpotente a un unique encodage ξ_v de support ≤1 (zéro inclus). Pour chaque triple j, ajouter les cinq équations linéaires

    Σ_{i=1}^3 R(P_{i−1}) ξ_{v_i}=s_j,           (4)

avec s_j=0 si T_j=I, et s_j l'encodage unique de N_j=T_j+I si T_j est une involution non triviale. Dans ce dernier cas, ajouter des équations linéaires imposant que chacun des trois R(P_{i−1}) ξ_{v_i} n'ait de support que sur la direction de N_j. Si T_j n'est ni I ni une involution, rejeter immédiatement la diagonale.

**Théorème 3.** Le système linéaire relevé (4), avec les restrictions linéaires ci-dessus, admet une solution dont chaque bloc ξ_v possède au plus une coordonnée non nulle si et seulement si la diagonale D admet un bon certificat de rang ≤2.

Preuve. Du théorème 2, sur chaque triple correct les nilpotents transportés s'alignent, et sur chaque triple incorrect ils s'alignent avec N_j. Leurs encodages vérifient (4). Réciproquement, une solution à support ≤1 par bloc se projette par π vers des corrections nilpotentes satisfaisant toutes les conditions du théorème 1 (pour T≠I les restrictions de direction sont incluses). Appliquer le théorème 2. ∎

Attention : dans W, la contrainte de support ≤1 n'est pas linéaire. Elle est la seule condition supplémentaire de ce relèvement ; supprimer cette condition donnerait une relaxation, pas un algorithme SAT général.

## 5. Algorithme exact à diagonale fixée et petite nullité

Construire (4), vérifier sa consistance par Gauss et calculer sa nullité k, après ajout des restrictions linéaires des triples incorrects. Si le système est inconsistant, la diagonale ne peut supporter aucun bon certificat. Sinon, énumérer les 4^k points de l'espace affine des solutions et tester le support de chaque bloc. Pour chaque point passant le test, calculer C_v=πξ_v et U_v=(I+C_v)D_v, puis vérifier U. Si aucun ne passe, la diagonale n'admet aucun bon certificat de rang ≤2. Le théorème 3 justifie les deux réponses. Si k=0, un unique point doit être testé ; si k=O(log n), le temps total est polynomial. Pour des hôtes de degré borné m=O(n), le coût dense naïf est O(n³+4^k n²) opérations dans K (le calcul d'une solution particulière et d'une base du noyau est inclus). En général remplacer n³ par un polynôme en n+m.

Ce test résout donc le choix parmi **tous** les certificats à diagonale fixée dans ce régime, et non uniquement ROUND sur le certificat initial. Il peut aussi être appliqué à une diagonale D candidate directement proposée, sans X₀. Il ne choisit pas D.

Le système homogène sous-jacent à (4) est une matrice à 5m lignes et 5n colonnes, constituée de blocs monomiaux dans les positions d'incidence. Si cette matrice a rang colonne plein, le système complet a nullité zéro quel que soit Y (pour ce H et ce D). Cas simple : D=I partout, R(P)=I, et la matrice est cinq copies de la matrice d'incidence ; si cette dernière est de rang colonne plein sur K, le test est polynomial. Ce cas ne signifie pas que D=I soit un bon choix pour des cibles arbitraires. En particulier, une cible d'ordre 3 ou 5 fait rejeter la diagonale immédiatement.

## 6. Contrôles de rang et portée exacte

Le script joint vérifie les 18 000 égalités de composition de R(g) sur les cinq directions pour g,h∈G. Il échantillonne également des hôtes simples 3-uniformes 4-réguliers par modèle de configuration avec rejet, et D indépendamment uniformes dans G^n (pas des diagonales fournies par une instance YES, ni des diagonales choisies après observation de Y). Le générateur pseudo-aléatoire est initialisé à 20261211. Résultats effectivement obtenus par élimination exacte sur K, sans les contraintes additionnelles des résidus involutifs :

| n | nombre de tirages (H,D) | nullités |
|---:|---:|---|
| 30 | 6 | 0,0,0,0,0,0 |
| 60 | 6 | 0,0,0,0,0,0 |

Ces 12 essais ne constituent **aucune** preuve probabiliste de rang plein, encore moins une preuve uniforme pour D choisi en fonction de Y. Ils testent la possibilité concrète d'un régime à petite nullité. La taille des exemples n'établit rien concernant les constantes d'expansion asymptotiques.

## 7. Ponts et limites

- L'existence du bon certificat par ajout d'un bbᵀ à un témoin, signalée par Nicolas et dans l'incrément 03, ne fournit pas la diagonale. Notre test permet de traiter une diagonale dans G une fois proposée, y compris si plusieurs certificats incompatibles avec un témoin sont connus pour cette même diagonale.
- Si le relèvement rend un témoin, le bit effacé et les transports de R se lisent par calcul direct. Si une recherche de diagonale produit seulement un témoin approché, il faudrait mesurer les violations et appliquer séparément la rigidité robuste et la réparation de R, sur leurs propres hypothèses. Aucun théorème d'approximation supplémentaire n'est revendiqué ici.
- Les diagonales générales (blocs de déterminant différent de 1) ne sont pas couvertes par les théorèmes 1–3. Le choix polynomial d'une bonne diagonale, même dans G^n, et une borne sur la nullité pour les diagonales calculées à partir de Y restent ouverts. La condition de support ≤1 pourrait elle-même être difficile lorsque la nullité est grande.
- L'équivalence avec P=NP de la construction générale sur les hôtes NP-complets à rang deux fourni dépend de la validation de la réduction annoncée par Nicolas. Rien ici ne fournit cette construction ou une borne inférieure. Ce résultat à diagonale fixée doit être utilisé comme un test et une réduction algorithmique, non comme une preuve de P=NP ou P≠NP.

Preuves algébriques sur papier, contrôle fini Python exécuté, aucun commit ni compilation Lean. Pas de nouvelle recherche bibliographique.
