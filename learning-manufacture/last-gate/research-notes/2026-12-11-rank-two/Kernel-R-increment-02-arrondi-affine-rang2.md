# Kernel-R — incrément 02 : arrondi affine du rang deux, lecture du bit et descente locale

11 décembre 2026 — note pour arbitrage. **Aucun résultat sur P versus NP n'est revendiqué.**

Objet : poursuivre l'incrément 01 (descente F₁₆) et les notes sur la rigidité robuste et la réparation de R, en construisant un algorithme polynomial effectif d'exploitation d'une matrice de rang deux. Le résultat principal est la résolution exacte du problème restreint à des listes locales de quatre lettres maximum, sans hypothèse d'origine extensionnelle de la matrice. Une vérification exhaustive finie, exécutée, est jointe. Les énoncés généraux sont sur papier ; pas de compilation Lean ni modification du dépôt.

## 0. Sources et hypothèses

- `Kernel-R-increment-01-descente-F16.md`, §§2–3 : décomposition canonique et critère extensionnel. La rigidité mixte du §5 reste à arbitrer ; le présent résultat principal n'en dépend pas.
- `A5-rang-un-F4-P-versus-NP.md`, §3 : les trois déterminants et les douze coordonnées des produits cycliques sont les quinze identités quadratiques locales. Les présentes preuves n'utilisent que ces identités, indépendamment de l'exhaustivité de l'espace des identités.
- `A5-PR56-rigidite-robuste-poncturation.md`, §§2–4 (verdict fourni par Nicolas : correct avec corrections) : sur les bons hôtes et hors témoins exceptionnels, t≤αm violations impliquent une distance au témoin ≤2t/3. Les paramètres restent dans la fenêtre réelle d'expansion du dépôt. Le décodeur par référence proche de la PR #55 intervient seulement dans le corollaire de réparation.
- PR #56 : https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/56 ; lecture du bit et cross normalisation sur la promesse. Head consulté : `72a42e84a6743a943a1bb836ad314b74ea8835a6`. La PR est ouverte au moment de la consultation.
- L'indication de Nicolas sur une réduction SAT avec rang deux fourni sur hôtes construits reste conditionnée à l'arbitrage complet des gadgets. L'incrément 02 ne prétend pas résoudre cette famille NP-complète.

Notations : K=F₄=F₂[ω]/(ω²+ω+1), L=F₁₆, G=SL₂(K)≅A₅. Une matrice normalisée X est symétrique, X₀₀=1. Les coordonnées autres que 0 sont groupées par blocs de quatre entrées de matrices 2×2. Le produit des trois lettres d'une contrainte ordonnée (u,v,w) doit être Y∈G.

## 1. Théorème principal : relations locales affines sur les listes du rang deux

**Théorème 1.** Soit X une matrice symétrique de rang exactement 2, normalisée et faisable pour les quinze identités locales sur un hôte quelconque. Décomposer canoniquement X=aaᵀ+bbᵀ, avec a₀=1, b₀=0. Noter A_v et B_v les blocs de a et b. Définir la liste des paramètres

    D_v = {λ∈K : det(A_v+λ B_v)=1}.

Pour tout triple ordonné (u,v,w) de second membre Y, la relation

    R = {(λ,μ,ν)∈D_u×D_v×D_w :
          (A_u+λB_u)(A_v+μB_v)(A_w+νB_w)=Y}

est vide ou un sous-espace affine de K³ **considéré comme F₂⁶**. Il ne s'agit pas d'une assertion d'affinité sur K. Aucune hypothèse d'indépendance des variables ni de nature aléatoire de l'hôte. Les triples sont supposés à variables distinctes ; si une variable se répète, on peut de toute façon intersecter la relation avec l'égalité des paramètres répétés.

### 1.1. Rappel de la décomposition

La première colonne fixe a. Le complément de Schur S=X+aaᵀ a rang 1, et sa première ligne et colonne sont nulles. Toute matrice symétrique de rang 1 sur K est bbᵀ pour un b unique (perfection du corps fini, unicité de la racine carrée). D'où le calcul polynomial du couple. Le cas rang 1 se résout directement par la première colonne.

### 1.2. Équations locales effectivement utilisées

Pour trois blocs (A_i,B_i), i=1,2,3, la faisabilité signifie

    det(A_i)+det(B_i)=1 (i=1,2,3),
    A₁A₂+B₁B₂ = Y adj(A₃),
    A₂A₃+B₂B₃ = adj(A₁) Y,
    A₃ Y⁻¹ A₁+B₃ Y⁻¹ B₁ = adj(A₂).

L'adjointe est linéaire en dimension 2. Les trois premières sont trois équations scalaires et les trois suivantes sont douze équations scalaires. Total : quinze. Aucune substitution des produits croisés A_i B_j n'est imposée.

### 1.3. Normalisation par un choix local valide

Si R est vide, le théorème est immédiat. Sinon, choisir un de ses éléments (λ*,μ*,ν*) et noter U_i=A_i+λ_i*B_i∈G. Alors U₁U₂U₃=Y. Poser L₀=I, L₁=U₁, L₂=U₁U₂, L₃=Y. Remplacer simultanément, pour i=1,2,3,

    A'_i=L_{i−1} A_i L_i⁻¹,  B'_i=L_{i−1} B_i L_i⁻¹.

Ces transformations préservent les déterminants, puisqu'elles ont des facteurs de déterminant 1. Elles transportent le produit vers Y'=I, et le choix valide vers I dans chaque bloc. Elles préservent les paramètres λ,μ,ν et donc la relation R exactement.

Elles transportent également les trois identités bilinéaires : par exemple le membre gauche de la première devient L₀(A₁A₂+B₁B₂)L₂⁻¹ ; le droit devient adj(A'_3)=L₃ adj(A₃)L₂⁻¹=Y adj(A₃)L₂⁻¹. Le deuxième se transporte par L₁ et L₃⁻¹ et le troisième par L₂ et L₁⁻¹, en utilisant adj(PQ)=adj(Q)adj(P) et adj(L_i)=L_i⁻¹. Ainsi, dans la normalisation, les trois équations sont A'_i A'_{i+1}+B'_i B'_{i+1}=adj(A'_{i+2}) (indices cycliques).

### 1.4. Vérification exhaustive finie

Les blocs normalisés admissibles sont tous les couples (A,B) de matrices 2×2 sur K vérifiant det A+det B=1 et I∈{A+λB:λ∈K}. On en compte exactement 257. Le programme C++ joint les construit en parcourant les 256² couples possibles, sans échantillonnage. Il parcourt ensuite les 257³=16 974 593 triplets, filtre ceux qui satisfont les trois identités matricielles cycliques, puis évalue les 64 choix de paramètres. Pour chaque relation non vide, il translate par l'un de ses points et vérifie la fermeture par XOR (addition de F₂⁶). La fermeture par addition et la présence de zéro équivalent exactement au caractère de sous-espace sur F₂.

Résultats effectivement obtenus :

| cardinal de R | nombre de triplets normalisés faisables |
|---:|---:|
| 1 | 7116 |
| 2 | 6784 |
| 4 | 3384 |
| 8 | 264 |
| 16 | 2925 |
| 64 | 1 |
| **total** | **20474** |

Aucune relation non affine. Le programme vérifie les valeurs attendues par assertions. Le code `A5-rank2-local-lists-check.cpp` est autonome (C++17). Compilation et exécution effectuées avec succès. Ce contrôle fini, couplé à la normalisation prouvée, établit l'énoncé pour toute cible Y et tous les couples admissibles, et non seulement pour les exemples énumérés avant normalisation. Il reste à formaliser le calcul fini en Lean. ∎

Note : un premier test sur le cas où les deux candidats A+ωB et A+ω²B ont tous deux déterminant 1 à chaque site, a parcouru 60³=216000 configurations normalisées supplémentaires. Parmi elles 3840 satisfaisaient les identités, et les relations booléennes étaient toutes affines ou vides. Le programme Python `A5-rank2-rounding-check.py` documente ce test plus restreint ; il n'est pas nécessaire pour le théorème 1.

## 2. Algorithme uniforme exact de lecture dans les listes

**Corollaire 2.** Étant donnés H,Y et une matrice faisable X de rang deux pour les identités ci-dessus, on peut décider en temps polynomial si existe un témoin z compatible avec toutes les listes

    z_v∈{A_v+λ B_v:λ∈K} ∩ G,

et en produire un si oui. Le paramètre λ est indépendant d'un site à l'autre. On ne se limite pas à la droite affine globale a+λb de l'incrément 01. L'espace de recherche comporte potentiellement 4^n choix ; l'algorithme n'en fait pas l'énumération globale.

Pseudo-code :

    ROUND(H, Y, X):
        calculer a,b par complément de Schur
        pour chaque v, énumérer les quatre paramètres du domaine D_v
        si un domaine est vide : retourner ECHEC_LISTES
        pour chaque contrainte j, énumérer sa relation R_j (64 choix)
        si une relation est vide : retourner ECHEC_LISTES
        écrire D_v et R_j comme systèmes affines sur les bits des paramètres
        assembler les systèmes en 2n inconnues booléennes
        résoudre par élimination de Gauss sur F2
        si inconsistant : retourner ECHEC_LISTES
        construire z_v=A_v+λ_v B_v pour la solution trouvée
        vérifier les déterminants et le mot F_H(z)=Y
        retourner z

Un domaine D_v est vide ou affine : la condition est un polynôme de degré ≤2 en λ, donc son ensemble de racines a 0,1,2 ou 4 éléments ; un sous-ensemble de ces tailles du plan F₂² est affine (hors ensemble vide). Pour chaque relation non vide, prendre un point, calculer une base des différences et son orthogonal, ce qui donne au plus six égalités affines. Le théorème 1 assure l'exactitude de cette représentation. Assemblage O(n+m) égalités ; une élimination de Gauss naïve et la décomposition explicite de X coûtent un temps polynomial, par exemple O((n+m)^3) opérations élémentaires. Chaque réussite produit un vrai témoin, quel que soit l'hôte. Chaque échec exclut uniquement les témoins des listes, et non tous les témoins de H,Y. Si X a rang 1, la première colonne fournit déjà un vrai témoin.

**Lecture du bit effacé.** Construire les relations pour les contraintes visibles, en omettant la ligne j. Si le système affine est soluble, récupérer z et calculer b(F_H(z)_j). Sur la promesse de complétion unique, ce bit est nécessairement exact, même si plusieurs choix des paramètres donnent des témoins. Hors promesse, un témoin visible ne certifie pas l'unicité de la complétion. On ne déduit pas de l'inconsistance du système affine que la promesse est vide. En particulier, on ne dispose pas encore d'un oracle total de décision SAT ou de complétion forcée.

**Pont robuste.** On peut éliminer les contraintes à relation vide, ainsi que toutes celles incidentes aux domaines vides (ces dernières sont déjà à relation vide). Remplacer les domaines vides par une lettre arbitraire de G. Si le système affine des autres relations est soluble, la proposition construite satisfait toutes les contraintes gardées. Le nombre t de lignes éliminées est calculé à partir de X et Y. Si t est assez petit pour la rigidité robuste du dépôt, sur un témoin planté non exceptionnel, la distance de la proposition au vrai témoin est ≤2t/3. Dans le rayon de correction, `BallDecoder` de la PR #55 termine. Si le système affine restant est inconsistant, aucune garantie de réparation : la recherche d'un sous-système satisfaisable à grande densité n'est pas résolue ici. Le choix des suppressions est calculable depuis X,Y, non fourni par une information cachée sur z.

## 3. Renforcement pour une solution connue dans F₁₆ : descente des blocs singuliers

**Lemme 3 (vérification finie).** Soit θ∈L\K vérifiant θ²+sθ+1=0, s∈{ω,ω²}. Soient N₁,N₂,N₃ des matrices nilpotentes 2×2 sur K (trace et déterminant nuls). Si

    (I+θN₁)(I+θN₂)(I+θN₃) ∈ M₂(K),

alors ce produit vaut I.

Il y a exactement 16 matrices nilpotentes dans M₂(K), incluant zéro. Le programme Python autonome `A5-rank2-nilpotent-descent-check.py` énumère 16³=4096 triplets pour une racine de chacun des deux polynômes irréductibles. Pour chaque s, exactement 76 triplets ont produit dans le corps de base ; les 76 donnent I. La racine conjuguée donne la même assertion par Frobenius. Le calcul a été exécuté et vérifié par assertions. ∎

**Corollaire 4.** Soit w_v=A_v+θB_v une solution dans SL₂(L) de l'hôte à cibles dans SL₂(K), et X son moment projeté normalisé (π(1)=1, π(θ)=0, π(θ²)=1). Poser S={v:det(B_v)≠0}. Alors, pour chaque v hors S, A_v∈G ; et chaque contrainte ne rencontrant pas S est satisfaite par les A_v.

Preuve. La condition det(w_v)=1, en comparant les coefficients de 1 et θ, donne det(A_v)+det(B_v)=1 et polar(A_v,B_v)+s det(B_v)=0. Hors S, det(A_v)=1 et polar(A_v,B_v)=0. Ainsi A_v⁻¹ B_v a trace et déterminant nuls. Sur une contrainte extérieure à S, normaliser les A_i vers I par la jauge de §1.3 (cette fois avec L₃=A₁A₂A₃, sans supposer que ce produit vaut Y). Les B'_i sont nilpotentes, puisque les transformations préservent la condition de déterminant du pinceau et le nouveau A'_i=I. Le produit normalisé des w_i est Y(A₁A₂A₃)⁻¹∈G. Le lemme 3 implique que ce produit vaut I, donc A₁A₂A₃=Y. ∎

Conséquences :

- Si tous les B_v sont singuliers, la première colonne de X est déjà un témoin de base. Cela vaut pour les hôtes construits aussi, sans hypothèse de rigidité.
- Si S n'est pas vide, remplir ses variables par l'identité et garder A_v ailleurs. Dans le cas 4-régulier, au plus 4|S| équations sont violées. La même réparation robuste donne une reconstruction exacte sur les bons témoins plantés, si 4|S| est dans la fenêtre autorisée. Pour une solution extensionnelle exacte sur ces bons témoins, l'incrément 01 donne déjà, sous sa nouvelle rigidité mixte à arbitrer, que w=z. Le présent corollaire est indépendant et déterministe, y compris sur les hôtes adverses.
- Variante approchée : si les déterminants extensionnels sont satisfaits et si le produit extensionnel est correct hors d'un ensemble J de contraintes, le même argument donne au plus |J|+4|S| violations. Il n'est pas nécessaire de résoudre un système d'équations sur F₁₆ pour arrondir un tel témoin déjà fourni.

Enfin, lorsque det(B_v)≠0, la condition de déterminant de la liste de §1 est exactement λ²+sλ+1=0, irréductible sur K. Donc D_v est vide. Hors S, D_v=K. Pour un point extensionnel, le défaut de couverture des listes a donc un diagnostic local exact. L'obstruction à la descente ne peut pas se cacher dans le cas où tous les B_v sont singuliers.

## 4. Contre-test explicite : aucune garantie générale de couverture

Il est indispensable de ne pas confondre l'algorithme polynomial du §2 avec un décideur de l'image. Voici un exemple de rang 2 faisable sur une instance satisfaisable, mais qui ne permet aucun arrondi dans les listes.

Fixer s∈{ω,ω²} et θ²+sθ+1=0. Dans L,

    P=diag(θ,θ+s),     Q=P⁻¹=diag(θ+s,θ),   R=I.

Puisque θ(θ+s)=1, ces trois matrices ont déterminant 1 et PQR=I. Leurs blocs de coordonnées de base sont

    A₁=diag(0,s),   B₁=I,
    A₂=diag(s,0),   B₂=I,
    A₃=I,           B₃=0.

Avec a₀=1,b₀=0, X=aaᵀ+bbᵀ est normalisée, de rang exactement 2, faisable pour les quinze identités ; c'est le moment projeté de (P,Q,I). Le mot public I admet le témoin (I,I,I). Néanmoins det(A₁+λB₁)=det(A₂+λB₂)=λ²+sλ, et aucun λ∈K ne donne 1. Les deux premières listes sont vides, la troisième contient I.

Pour en faire un hôte simple 4-régulier : prendre trois parties de quatre variables a_i,b_j,c_k, i,j,k∈Z/4, et les seize triples (a_i,b_j,c_{i+j}), tous de cible I. Chaque variable apparaît dans quatre triples et tous les supports sont distincts. Attribuer le même couple (A₁,B₁) à tous les a_i, etc. La matrice X reste de rang 2 et faisable, et le témoin entièrement I existe. Les huit premiers domaines sont vides. Le programme Python joint vérifie explicitement les identités locales, les listes et la régularité de cet exemple.

Ce contre-test est sur hôte construit et sur un mot très exceptionnel, pas sur la loi plantée typique de l'incrément 01. Il réfute l'implication universelle « une matrice faisable de rang deux contient un témoin dans ses listes dès que l'instance est satisfaisable ». Il n'exclut aucun autre algorithme utilisant X.

## 5. Ponts acquis et problème résiduel

- Rang deux faisable → système affine de choix locaux → témoin dans les listes (ou certificat d'absence dans les listes) : algorithmique, polynomial, exact ; preuve sur papier avec une vérification finie exhaustive.
- Lecture du bit : si la complétion visible est unique et que les listes laissent un témoin, le bit est lu exactement. Les transformations de port et le mécanisme de réparation de R sont utilisables sous leurs hypothèses.
- Solution dans l'extension → première colonne correcte hors des blocs B inversibles et des contraintes extensionnelles violées : lemme déterministe, contrôle fini. Le budget de violations obtenu est observable.
- Rang deux arbitraire → couverture utile des listes : non démontré et faux dans sa formulation universelle (contre-test explicite).
- Construire efficacement une matrice de rang deux donnant un système affine soluble et assez peu de violations, à partir de Y seul : ouvert sur les bons hôtes plantés. Une telle construction pourrait donner un inverseur polynomial sur la distribution plantée, mais pas à elle seule P=NP.
- Sur les hôtes construits de la réduction de Nicolas, une méthode uniforme qui traite aussi les instances où les listes échouent et décide le rang un global serait requise pour conclure P=NP. Une impossibilité contre tout algorithme polynomial, et non seulement ROUND, serait requise pour P≠NP.

L'apport nouveau n'est donc pas une reformulation de la cible : c'est un algorithme effectif qui élimine toute la recherche combinatoire **dans le produit des listes associé à une matrice faisable de rang deux**. Il rend le problème de choisir ou de transformer cette matrice plus précis. Aucune preuve que les matrices adéquates existent ou se construisent en temps polynomial sur les instances NP-complètes n'a été obtenue.
