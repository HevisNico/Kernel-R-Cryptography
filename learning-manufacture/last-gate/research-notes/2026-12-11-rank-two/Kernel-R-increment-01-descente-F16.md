# Kernel-R — incrément 01 : rang deux, descente de corps et rigidité mixte

11 décembre 2026. **Note pour arbitrage ; aucune solution de P versus NP.**

Objet : relier les trois dernières passes (rang matriciel, rigidité robuste et recherche d'une première approximation) à l'indication de Nicolas sur une réduction SAT avec solution de rang 2 fournie. Ce fichier ajoute des résultats, sans remplacer les notes antérieures. Les preuves générales sont sur papier. Le calcul fini joint est effectivement exécuté. Aucun commit ni compilation Lean.

## 0. Dépendances et corrections de portée

- `A5-rang-un-F4-P-versus-NP.md`, §§1–3 : SL₂(F₄) ≅ A₅, équivalence entre témoin et matrice symétrique de rang 1 normalisée, 15 identités quadratiques locales. Pour la relaxation locale, la borne de rang 10 a ensuite été améliorée à 3 dans la conversation : X=e₀e₀ᵀ+uvᵀ+vuᵀ, avec u,v portant respectivement E₁₁,E₂₂ à chaque variable et coordonnée 0 nulle. Les déterminants linéarisés valent 1, les produits bilinéaires et membres droits linéaires sont nuls. Cela concerne la relaxation locale, pas les contraintes globales de rang 1.
- `A5-PR56-rigidite-robuste-poncturation.md`, §§1–4, arbitré par l'équipe (verdict fourni par Nicolas) : expansion, comptage des types et rigidité robuste. Employer κ dans la fenêtre réelle d'expansion du dépôt (la valeur conservatrice κ≤5·10⁻¹⁰ est citée dans le verdict) ; α=κ³/100, γ=κ²/100. Le résultat est sur les témoins plantés non exceptionnels et simultané en les propositions ; ce n'est pas une borne pour tous les mots adverses. Une poncturation utilisée par un décodeur doit être fixée, ou son codage doit être payé. La présente note ne sélectionne aucun S en fonction de l'entrée pour un décodeur.
- `A5-inversion-approchee-contraction.md` : obstruction à une initialisation locale faiblement biaisée ; elle ne concerne pas un algorithme général. La présente passe teste une source globale de propositions, la solution d'un système dans un corps plus grand.
- Indication nouvelle de Nicolas : une réduction sur hôtes construits, simples et 4-réguliers, fournissant une matrice faisable de rang 2 obtenue d'une solution dans SL₂(F₁₆). Le dossier complet de la réduction et de la régularisation n'a pas été fourni dans ce tour. Les faits de groupe et la projection de rang 2 sont contrôlés ici indépendamment ; la NP-complétude de cette famille précise reste conditionnée à l'arbitrage de la réduction complète.

Notations : K=F₄, L=F₁₆, G=SL₂(K) (ordre 60), J=SL₂(L) (ordre 4080). Le groupe G est inclus dans J. F_H utilise les mêmes triples ordonnés et le même produit dans les deux groupes. Le système polynomial de base comprend les déterminants égaux à 1 et les identités AB=Y adj(C), BC=adj(A)Y, CY⁻¹A=adj(B) pour chaque triple. Ces identités sont valables sur toute extension lorsque les déterminants valent 1. La linéarisation symétrique impose X₀₀=1. Les logarithmes sont naturels.

## 1. Contrôle du mécanisme de Nicolas

L'algorithme `A5-descente-F16-check.py` représente F₁₆ par F₂[T]/(T⁴+T+1), et son sous-corps F₄ par les racines de x⁴=x. Il énumère les deux groupes, les éléments d'ordre 17 et les décompositions ordonnées Y=P Q, P,Q d'ordre 17.

Résultats effectivement obtenus :

- |G|=60, |J|=4080 ; 1920 éléments de J ont ordre 17.
- Parmi les 60 cibles de G, 15 ont 896 décompositions ordonnées, 44 en ont 960, et l'identité en a 1920. Chaque cible est donc un produit de deux éléments d'ordre 17.
- gcd(119,60)=1 : P^119=I impose P=I dans G. Les éléments d'ordre 17 de J satisfont P^119=I puisque 17 divise 119.

Ces faits confirment l'algèbre de la relaxation proposée. Ils ne constituent pas une vérification des gadgets d'occurrences, de la simplicité, de la régularisation, de la taille ni du port effacé de la réduction complète. Une solution dans l'extension ne prouve en général pas qu'il existe une solution dans le corps de base.

## 2. Décomposition canonique d'une matrice de rang deux

**Lemme 1.** Soit X une matrice symétrique sur K, de rang exactement 2, avec X₀₀=1. Il existe deux vecteurs uniques a,b tels que

    X = aaᵀ + bbᵀ,   a₀=1, b₀=0, b≠0.

Preuve. La première colonne donne nécessairement a=Xe₀. En éliminant la première ligne et colonne (pivot 1), le complément de Schur S=X+aaᵀ a rang 1, avec première ligne et colonne nulles. Toute matrice symétrique non nulle de rang 1 s'écrit c uuᵀ, c≠0. Dans K la racine carrée est unique, donc S=bbᵀ avec b unique. On peut calculer b à partir d'une diagonale non nulle de S. Cela coûte un nombre polynomial d'opérations, O(N²) pour une matrice N×N explicite. ∎

Pour chaque équation polynomiale F sur les N−1 coordonnées autres que 0, écrire F=q+ℓ+c avec q homogène de degré deux, ℓ linéaire et c constant. Désignons aussi par a,b leurs vecteurs de coordonnées non normalisées. La linéarisation évaluée sur X vaut exactement F(a)+q(b). Par conséquent la faisabilité de X signifie

    F(a) = q(b)         (pour toutes les équations F).

La droite affine des vecteurs de première coordonnée 1 dans l'espace des colonnes de X est exactement {a+λb : λ∈K}. La question de rang un **dans cet espace de colonnes** est donc facile : tester quatre valeurs de λ. Elle n'est pas équivalente à la recherche globale d'un rang un dans l'espace affine initial.

## 3. Critère exact d'origine dans l'extension quadratique

**Lemme 2.** Pour une matrice X comme au lemme 1, faisable pour le système de base, définir pour chaque équation

    d_F = q(a+b)+q(a)+q(b)+ℓ(b),
    c_F = q(b).

Alors X est le moment projeté d'une solution dans L, pour une projection K-linéaire π:L→K telle que π(1)=1, **si et seulement si** il existe s∈{ω,ω²}, où ω²+ω+1=0, vérifiant

    d_F = s c_F         pour toutes les équations F.

Dans le sens direct, « moment projeté » signifie Xᵢⱼ=π(xᵢ xⱼ) pour un vecteur solution x∈Lᴺ, x₀=1, et pour une même projection π sur toutes les entrées. Le critère ne suppose pas que toute matrice de rang deux soit de cette forme.

Preuve. Si X est un tel moment, choisir un générateur θ de ker π. Comme π(1)=1, θ∉K, et son polynôme minimal est θ²+sθ+t=0 avec s,t∈K*, donc π(θ²)=t. Multiplier θ par t^{-1/2} (racine carrée dans K) pour normaliser π(θ²)=1. Le polynôme minimal devient θ²+s'θ+1. Sur K, X²+X+1 a ses deux racines ω,ω² ; les deux autres valeurs s'=ω,ω² donnent les deux polynômes irréductibles de cette forme. La valeur s'=0 donne (X+1)², donc n'est pas possible. Le programme joint vérifie ces faits et la conjugaison θ⁴=θ+s'.

Décomposer x=a'+θb'. Alors π(xᵢ xⱼ)=a'ᵢa'ⱼ+b'ᵢb'ⱼ, a'₀=1, b'₀=0. Le lemme 1 identifie a'=a, b'=b. Pour chaque F, en caractéristique 2,

    F(a+λb)=F(a)+λ d_F+λ² c_F
             =(1+λ²)c_F+λ d_F.

En λ=θ, on a 1+θ²=s'θ, donc F(a+θb)=θ(d_F+s'c_F). L'annulation simultanée équivaut au critère. Réciproquement, si le critère tient, prendre une racine θ∈L\K du polynôme X²+sX+1 et π(a+θb)=a. Alors x=a+θb est une solution, et son moment projeté est X. ∎

Le test coûte O(nombre de termes des équations) après la décomposition de X : seules deux valeurs globales de s sont à essayer. En cas de succès, la solution dans L est explicitement reconstruite. Si s est admissible et c_F≠0 pour au moins une équation, alors

    F(a+λb)=(λ²+sλ+1)c_F

et **aucun** λ∈K ne donne une solution dans la droite affine du lemme 1. Il peut exister une solution ailleurs. Si tous les c_F sont nuls, la faisabilité implique déjà F(a)=0 pour toutes les équations, et a donne un rang 1 (sans devoir tester s). Le cas particulier où le critère tient aussi donne d_F=0 pour tout F et toutes les valeurs λ sont alors des solutions.

Le contrôle des produits projetés est global : une relation d_F=s c_F vérifiée avec un s différent d'une équation à l'autre ne suffit pas. De même, la connaissance d'un seul moment de rang deux n'autorise pas à chercher la solution uniquement dans son espace de colonnes. Ce point est important pour interpréter la réduction annoncée par Nicolas.

## 4. Descente et poncturation : obstruction déterministe de Frobenius

Soit y∈G^m (pas nécessairement honnête) et w∈J^n une proposition. Poser σ(x)=x⁴ sur chaque coefficient, et S={v:w_v∉G}. La différence entre w et σ(w) est exactement S. En effet, w_v est fixé par σ si et seulement si tous ses coefficients sont dans K. Comme y est dans K et le produit est polynomial,

    F_H(σ(w)) = σ(F_H(w)).

Une ligne satisfaite par w est également satisfaite par σ(w). Toute ligne qui rencontre S exactement une fois doit être violée, par la latinité du produit dans J. Ainsi si w viole t lignes,

    |∂₁S| ≤ t.

Sous l'expansion |N(S)|≥11|S|/4 pour |S|≤κn, ceci donne |S|≤2t/3 tant que |S|≤κn. En particulier, pour t=0, S est un stopping set. Si le host ne possède aucun stopping set non vide de taille ≤0.45n (hypothèse du dépôt), une solution exacte dans l'extension est soit entièrement dans G, soit extérieure à G sur plus de 0.45n variables. Ceci vaut pour chaque mot y, y compris impossible sur G, et ne nécessite pas Proposition P.

Si w est déjà proche du corps de base, on peut arrondir en conservant toutes ses lettres de G et en remplaçant les autres par l'identité. Le nombre de lignes supplémentaires violées est ≤4|S|. Cette proposition de base peut être vérifiée et éventuellement réparée. Il faut une borne sur |S| pour que cette opération soit utile ; le lemme de Frobenius ne fournit pas cette borne en général.

## 5. Théorème nouveau : rigidité mixte G ⊂ J

**Énoncé.** Prendre 0<κ≤0.01 assez petit pour que l'expansion à 11/4 sur les ensembles de taille ≤κn tienne avec haute probabilité dans le modèle de configuration (3,4), conditionné à la simplicité. Poser α=κ³/100, γ=κ²/100. Avec haute probabilité sur H, il existe un ensemble E_H⊆G^n de masse au plus exp(-γn/2) tel que

    pour tout z∈G^n\E_H, pour tout w∈J^n,
    t=d_Ham(F_H(z),F_H(w))≤αm
       implique d_Ham(z,w)≤2t/3.

En particulier, le témoin z est l'unique témoin dans J^n quand son mot est donné. Il ne s'agit pas d'une affirmation pour tous les mots, ni de l'injectivité de F_H sur J^n. L'échelle asymptotique est au moins aussi grande que celle du théorème robuste précédent (degré polynomial des facteurs de types beaucoup plus élevé ici).

**Preuve, moitié globale.** Dans le calcul entropique de la note robuste, remplacer G² par K₀=G×J et garder la diagonale Δ={(g,g):g∈G}. |K₀|=244800, |Δ|=60. Pour une paire (z,w) de type de sommets ν sur K₀ et de type ordonné de triples Q, la moyenne des trois marginales de Q est ν. La violation est l'événement que le produit des trois lettres de K₀ n'appartient pas à Δ. Supposer ν(K₀\Δ)≥κ, et e=Q[violation]≤α.

L'entropie vérifie

    H(Q) ≤ 3H(ν),
    H(Q) ≤ 2H(ν)+ln60+f(α),
    f(α)=h(α)+α ln(4079).

En effet, fixer deux lettres laisse exactement 60 possibilités pour la troisième si le produit est dans Δ, et 244740=60·4079 sinon, quelle que soit sa position. Appliquer la règle de chaîne, puis moyenner les trois majorants. h est l'entropie binaire. f croît dans la fenêtre considérée.

Poser Ψ=(4/3)H(Q)−3H(ν). Si Ψ≥ln60−γ, alors comme précédemment

    ln60−γ ≤ H(ν) ≤ ln60+3γ+4f(α),
    D_KL(Q || ν^⊗3) ≤ 3(γ+f(α)).

Pour des lettres indépendantes A,B,C de loi ν, Pinsker donne

    Pr[ABC∉Δ] ≤ η=α+sqrt(3(γ+f(α))/2) < κ/2.

Les mêmes constantes conviennent : h(x)≤x(1+ln(1/x)), donc f(α)≤γ sur 0<κ≤0.01, puisque κ(1+ln4079+ln100+3ln(1/κ)) est croissant sur cet intervalle et vaut moins de 0.28 à son extrémité. Alors η≤κ³/100+sqrt(3)κ/10<κ/2.

Fixer A,B, puis B,C, par moyennage produit deux classes C_l=aΔ et C_r=Δa de masse ≥1−η chacune (choisir a dans leur intersection, non vide). Leur intersection a masse >1−κ et cardinal |Δ∩a⁻¹Δa|. Si ce sous-groupe est propre, son ordre est au plus 30, simplement par Lagrange. Dès lors

    H(ν) ≤ ln30+h(κ)+κ ln244800 < ln60−γ,

contradiction. Pour la dernière inégalité, majorer le membre de gauche à κ=0.01 : il est inférieur à 3.582, alors que ln60−γ>4.094−0.000001.

Reste le cas où a=(g,h) normalise Δ. Il implique que h⁻¹g centralise G dans J. Or le centralisateur de G dans J est trivial : une matrice commutant avec les deux unipotentes [[1,1],[0,1]] et [[1,0],[1,1]] doit être scalaire, puis son déterminant 1 impose le scalaire 1 en caractéristique 2. Les deux unipotentes appartiennent à G. Le programme joint confirme ce centralisateur par énumération. Ainsi N_{K₀}(Δ)=Δ. Les deux classes sont donc Δ, qui a masse ≥1−η, contradictoire avec ν(K₀\Δ)≥κ. Finalement Ψ<ln60−γ pour tous les types éloignés admissibles.

**Comptage.** Exactement comme dans la note arbitréе, le nombre espéré de paires de types ν,Q dans le modèle de configuration est

    multinomial(n;nν) · multinomial(m;mQ) / multinomial(4n;4nν).

L'alphabet K₀ est fixe. Le nombre de types est polynomial en n, de même que les préfacteurs du calcul multinomial. Le nombre espéré de paires éloignées et quasi-satisfaisantes est donc au plus poly(n) exp(n(ln60−γ)). Pour n suffisamment grand, Markov assure avec probabilité ≥1−exp(-γn/4) que leur nombre est ≤60^n exp(-γn/2). Le conditionnement à la simplicité coûte un facteur borné. Le nombre de z ayant un tel partenaire est au plus le nombre de paires. C'est l'ensemble exceptionnel E_H. Intersecter avec l'événement d'expansion.

**Moitié locale.** Pour z hors E_H et t≤αm, la distance d=|D| est <κn. Le produit est latin dans J, donc chaque ligne de ∂₁D est violée. Par expansion, |∂₁D|≥2|N(D)|−4|D|≥3d/2. Donc d≤2t/3. ∎

Le même mécanisme marche pour SL₂(F_{4^d}) pour tout d fixé, avec constantes adaptées au cardinal de l'extension ; le centralisateur des deux unipotentes reste trivial. Il ne donne pas une borne uniforme si d croît avec n. Plus généralement, la condition déterminante dans la preuve entropique est N_{G×J}(Δ)=Δ, équivalente ici à C_J(G)=1, pas la seule non-solvabilité. Il ne faut donc pas en déduire une distinction générale entre groupes résolubles et non résolubles.

## 6. Pont algorithmique avec l'inversion approchée

Soit z hors E_H, y=F_H(z). Supposons qu'un calcul fournisse une proposition w dans J^n avec t≤αm violations. La rigidité mixte donne d(w,z)≤2t/3. Produire w'∈G^n en conservant les lettres de w dans G et en remplaçant les autres par l'identité. Toute coordonnée correcte de w est conservée, d(w',z)≤2t/3. Le décodage par référence proche de la PR #55 (`BallDecoder.lean`, sous l'expansion et dans la fenêtre de correction) termine alors si cette distance est dans son rayon. On peut réduire α davantage au besoin. Cela fournit un transfert effectif, pas une simple comparaison de distances.

Pour une matrice de rang 2 X, le test du §3 donne une procédure polynomiale d'extraction **lorsque** son origine dans l'extension est certifiée. Plus généralement, si le même s satisfait les relations pour les déterminants et pour toutes les identités nécessaires hors t contraintes, on obtient une proposition w∈J^n à au plus t violations, et le transfert précédent s'applique. Les déterminants doivent être satisfaits pour toutes les variables afin que w soit une proposition dans J ; autrement les compter séparément dans le budget de réparation.

Sur un bon mot planté, une matrice de rang 2 exacte ne peut pas passer le test du §3 : b≠0 ferait qu'une coordonnée de a+θb est extérieure à K, alors que la rigidité mixte impose w=z∈G^n. Ceci n'exclut pas les matrices de rang 2 non issues de l'extension. Par exemple, à partir d'un témoin de base x, ajouter bbᵀ à xxᵀ, avec b₀=0 et un unique bloc non nul de rang matriciel 1, conserve toutes les identités quadratiques locales : les déterminants de ce bloc sont nuls et aucun produit croisé ne reçoit de contribution. Le rang devient 2, et la première colonne est déjà le témoin. Une matrice de rang 2 arbitraire n'a donc pas de comportement universel.

Une solution extensionnelle exacte non-base sur un mot public y certifie que y ne provient d'aucun témoin de base non exceptionnel au sens du §5. Elle ne certifie pas y∉Im_G(F_H) : des témoins de base exceptionnels peuvent coexister avec elle. Sur les hôtes construits de la réduction, de tels témoins extensionnels sont précisément fournis ; il n'y a pas de contradiction avec la rigidité aléatoire.

## 7. Ce qui est nouveau, et ce qui reste à faire

| Pont | Résultat et statut |
|---|---|
| rang 2 ↔ solution extensionnelle | Critère exact pour les moments projetés, après un complément de Schur ; preuve sur papier, contrôle fini du corps |
| extension → base (hôtes aléatoires, loi plantée) | rigidité mixte robuste ; preuve sur papier par le même comptage entropique, avec centralisateur dans un groupe différent |
| extension approchée → réparation | arrondi sans perte sur les positions correctes ; décodeur du dépôt sous ses hypothèses |
| extension sur hôtes construits → SAT | indication de Nicolas ; faits finis vérifiés ici, réduction complète non auditée dans cette passe |
| temps polynomial général pour trouver un rang 1 | ouvert |

Le calcul de rang deux dans l'extension fourni sur les hôtes construits est un objet instructif : si la réduction complète est correcte, il existe une famille NP-complète dont le rang un ne se décide pas simplement par l'existence d'une solution dans L. Notre théorème mixte montre que, sur les hôtes aléatoires, un algorithme qui résout exactement les instances plantées dans J résout déjà le problème d'inversion dans G avec probabilité 1−exp(-Ω(n)). Il reste à trouver un tel algorithme (ou à exclure tout algorithme uniforme polynomial) ; le théorème ne fait ni l'un ni l'autre. Pour P=NP, la réussite sur des hôtes aléatoires ne suffit pas : il faut une solution uniforme du problème NP-complet sur hôtes construits ou une autre réduction complète. Pour P≠NP, une impossibilité d'inversion même sur cette loi plantée suffirait si elle était établie contre tout algorithme polynomial.

### Vérifications et sources internes

- `A5-descente-F16-check.py` : énumération des deux groupes, décompositions d'ordre 17, puissance 119, centralisateur, polynômes minimaux et produit projeté. Exécuté avec succès.
- PR #55 : https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/55 (décodage par référence proche, sous hypothèses).
- PR #56 : https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/56 (plantations, produit direct, hôtes et masques).
- Verdict de Nicolas sur la rigidité robuste communiqué dans la conversation ; il n'arbitre pas automatiquement le nouveau théorème mixte.

Aucune recherche bibliographique nouvelle, aucun fichier Lean modifié ni recompilé. Cette note est incrémentale : pour la prochaine passe, distinguer la recherche d'une solution dans l'extension (déjà aussi informative que l'inversion sur bons hôtes plantés) de l'exploitation d'une matrice de rang deux quelconque (dont le caractère extensionnel est désormais testable).
