# Kernel-R — incrément 08 : réparer quatre conflits, quotient des nullités, et réparation du vécu

11 décembre 2026. **Note pour arbitrage ; aucune résolution de P contre NP.** Cet incrément continue les §§3–5 de l'incrément 07. Il répond également au contre-test des pigeons communiqué par Nicolas : une borne exponentielle pour son solveur par conflits n'est pas une borne pour tout algorithme. La preuve du contre-test et le code du solveur ne sont pas joints à ce tour ; je ne les ai donc pas revérifiés. Les trois résultats ci-dessous sont déterministes, sur papier. Le vérificateur autonome joint a effectivement été exécuté pour les contrôles des §§1–3. Pas de modification GitHub ni de compilation Lean.

## 0. Résultats et distinction des problèmes

- Deux espaces affines binaires séparément solubles, avec une paire de solutions fournie dont les supports se rencontrent **en un seul indice**, restent un problème NP-complet lorsqu'on demande une paire à supports disjoints. Dans la réalisation de l'incrément 07 sur hôte simple 4-régulier, on peut fournir un certificat matriciel de rang exactement deux ayant **quatre blocs correctifs non nilpotents**, tous les autres nilpotents. Le choix d'un bon certificat à la diagonale identité reste NP-complet. C'est une assertion sur la diagonale imposée, pas sur l'inversion sans cette restriction.
- Les nullités dues aux colonnes identiques peuvent être quotientées exactement. Le paramètre de l'algorithme d'énumération peut être la dimension de la projection d'une couleur sur les seuls indices où une exclusion reste nécessaire, et non la nullité entière. Ce résultat explique pourquoi les paires de remplissage de l'incrément 07 n'apportent pas une difficulté intrinsèque.
- En utilisant la réduction explicite de `HOST-MAP.md`, §1.12, par présence de clauses, la question **sans restriction de diagonale** est elle aussi NP-complète, même si l'on fournit un mot de groupe qui viole au plus une équation sur l'hôte non régularisé, quatre sur l'hôte simple 4-régulier. Cette dernière preuve est une conséquence de la réduction du dépôt (je n'ai pas réarbitré les gadgets de présence eux-mêmes). Elle ne contredit pas la rigidité et la réparation de R, dont les hypothèses de proximité d'un vrai témoin ou d'expansion et de loi plantée sont essentielles.

Ces assertions ne démontrent ni P=NP ni P≠NP. En particulier, « NP-complet avec un seul conflit initial » n'est pas une borne sur le temps de tous les algorithmes sans résoudre P contre NP.

## 1. Commutateur booléen : une seule clause fausse connue

Soit φ une formule 3-CNF, chaque clause portant trois variables distinctes. Créer une nouvelle variable s, et pour chacune de ses clauses (l₁ ∨ l₂ ∨ l₃) une variable fraîche t_i. Remplacer la clause par

    (¬s ∨ l₁ ∨ t_i) ∧ (¬t_i ∨ l₂ ∨ l₃).                 (1)

Ajouter la condition s=1. Si l'on veut rester strictement à trois variables distinctes par clause, prendre deux variables fraîches p,q et ajouter les quatre clauses

    (s ∨ p ∨ q), (s ∨ p ∨ ¬q),
    (s ∨ ¬p ∨ q), (s ∨ ¬p ∨ ¬q).                        (2)

Leur conjonction équivaut à s=1. Appelons ψ la nouvelle formule.

Si s=1, l'existence de t_i vérifiant (1) équivaut à l₁∨l₂∨l₃ : si l₁ est vrai, choisir t_i=0 ; sinon il faut t_i=1, et l₂ ou l₃ doit être vrai. Donc ψ est satisfaisable si et seulement si φ l'est. Toutes les clauses de ψ sont de taille trois avec trois variables distinctes. La construction est uniforme, de taille linéaire en φ.

Pourtant, l'affectation x⁰ qui met **toutes** les variables à 0 satisfait toutes les clauses (1), grâce à ¬s et ¬t_i. Elle satisfait exactement trois des quatre clauses (2). La seule clause fausse est (s∨p∨q). Cette clause et cette affectation sont connues sans résoudre φ.

## 2. Deux supports disjoints : NP-complétude à un conflit initial

Reprenons les gadgets de l'incrément 07, §§0 et 3, avec R=E₁₂ et B=E₂₁, coefficients binaires, et corrections C_v=r_v R+b_v B. Les cibles sont I, I+R, I+B. Une ligne à cible I impose la somme nulle des trois corrections ; une ligne à cible I+R (resp. I+B) impose trois corrections dans cet axe, de somme R (resp. B). Les solutions de cette relaxation ont trace nulle et donnent les quinze identités matricielles par substitution A_v=I+C_v, B_v=C_v. Les bonnes solutions exigent en outre det(C_v)=r_v b_v=0 à chaque sommet. Le lien avec les listes et ROUND est celui de l'incrément 05, §§2–4 et de l'incrément 07, §0. Toutes les identités sont aussi vérifiées directement sur les exemples du script.

Pour rappel : un sommet o est forcé à zéro par deux lignes, l'une rouge (o,r,s), l'autre bleue (o,t,u), auxiliaires frais. Le rouge ou bleu à o est impossible car les deux axes ont intersection zéro. On prend r=R,s=0,t=B,u=0. Pour chaque variable booléenne x, une ligne rouge (p_x,q_x,o) impose p_x+q_x=R. Les coefficients de p_x,q_x sont alors (1-x,x). Pour chaque clause l₁,l₂,l₃, une ligne bleue (b₁,b₂,b₃) impose la somme B, et trois lignes à cible I imposent h_i=r_{l_i}+b_i. Le sommet r_{l_i} est p_x pour un littéral positif, q_x pour un littéral négatif. Le support ≤1 de h_i interdit de sélectionner un littéral faux. Tout est binaire ; le passage depuis F₄, si nécessaire, se fait par projection des coordonnées des axes comme dans l'incrément 07, §1. La projection conserve la condition d'exclusion et les seconds membres binaires.

Appliquons cela à ψ. Pour construire les corrections fournies, prendre l'affectation x⁰ de §1. Dans chaque clause satisfaite, sélectionner un littéral vrai (un seul) ; dans la seule clause fausse, sélectionner arbitrairement un littéral. Mettre son choix b_i à B et les deux autres à zéro, et prendre h_i par la somme. Toutes les équations linéaires sont satisfaites. Exactement un sommet h_i, celui du littéral choisi dans la clause fausse, a correction R+B ; tous les autres ont correction 0,R ou B. Ainsi les deux systèmes affines binaires sont fournis avec des solutions r₀,b₀ dont les supports se rencontrent exactement en un indice. Ce témoin de la relaxation est calculable en temps polynomial.

**Théorème 1.** L'existence d'une paire de solutions à supports disjoints, étant donnés deux systèmes affines binaires et une paire de solutions avec exactement un conflit, est NP-complète.

Preuve. La réduction précédente donne une paire disjointe si et seulement si ψ, donc φ, est satisfaisable, par le gadget de l'incrément 07. Les solutions binaires sont des certificats NP. La propriété annoncée sur la paire fournie est vérifiable en temps polynomial. ∎

Il ne suffit donc pas d'avoir un algorithme dont la complexité est f(c)poly(n), c le nombre de conflits de la paire initiale, pour résoudre le problème : si un tel algorithme était correct sur toutes les entrées, il serait polynomial sur c=1 et donnerait P=NP. Il s'agit d'une implication, pas d'une preuve de l'impossibilité d'un tel algorithme.

### 2.1. Régularisation sans créer de nouveaux conflits de remplissage

La séparation des occurrences de l'incrément 07 §3.3 copie les corrections et force l'égalité grâce à des zéros frais. Le seul sommet mixte h_i n'apparaît que dans une ligne. Il n'est donc pas multiplié par cette étape. Après séparation, l'hôte J est simple, de degré au plus trois, et possède encore exactement un conflit dans sa correction fournie.

Faire quatre copies de J. Pour chaque sommet v et chaque place de degré manquante, prendre deux sommets frais p,q et les quatre lignes de cible I (v^(k),p,q), k=1,...,4. C'est la régularisation déjà démontrée dans l'incrément 07. Pour la relaxation fournie, choisir cette fois

    C_p = r_v R,   C_q = b_v B.

Leur somme vaut C_v, et ils sont tous deux nilpotents, même lorsque C_v=R+B. Il n'y a donc que les quatre copies du sommet h_i qui sont mixtes. Une bonne solution de J se prolonge exactement de la même façon, et une bonne solution de l'hôte régularisé se restreint à J. L'hôte final est simple et 4-régulier : chaque copie de v reçoit le nombre manquant de lignes, p,q ont degré quatre ; les quatre triples d'une paire ont des supports distincts et les nouvelles paires sont fraîches. L'étape est linéaire en la taille de J.

La matrice fournie est

    d=(1,I,...,I),  b=(0,C₁,...,C_n),
    X₀=ddᵀ+dbᵀ+bdᵀ=(d+b)(d+b)ᵀ+bbᵀ.

Elle a diagonale d_i² et rang exactement deux : b≠0 en raison des lignes à cible rouge ou bleue ; d,b sont indépendants, et la forme 2×2 [[1,1],[1,0]] de cette factorisation est inversible. Les équations de la relaxation impliquent toutes les quinze identités locales. À un sommet mixte, C_v=R+B est inversible et tr(C_v)=0, donc det(I+tC_v)=1+t² ; dans F₄ la liste de groupe ne contient que la diagonale I. Les autres blocs sont nilpotents.

**Corollaire 2.** Sur les hôtes A₅ construits, simples et 4-réguliers de cette réduction, décider si une diagonale identité admet un bon certificat de rang deux reste NP-complet quand l'entrée inclut un certificat faisable de rang exactement deux dont seuls quatre blocs correctifs sont non nilpotents. Ici « bon » et « rang deux » sont au sens des incréments 05 et 07 ; une solution nilpotente ne peut être nulle partout à cause des cibles non triviales. Ce corollaire n'affirme pas que l'instance de groupe sans restriction de diagonale soit NON lorsque φ est insatisfaisable.

En outre, remplacer les quatre lettres singulières I+C_v par I, et garder I+C_v ailleurs, produit un mot U⁰∈A₅^n qui viole au plus 16 équations. En effet, sur toute ligne ne rencontrant aucun des quatre sommets mixtes, les corrections sont nilpotentes. Une somme nulle de trois corrections dans {0,R,B} oblige les non nulles à être sur un axe commun (l'axe rouge ou bleu apparaît un nombre pair de fois) ; une ligne à cible involutive impose déjà l'axe. Les produits croisés y sont nuls et le produit vaut la cible. Seules les quatre étoiles, de quatre lignes chacune, peuvent être violées. Dans le remplissage choisi, les quatre sommets mixtes ont des étoiles disjointes et les 16 lignes sont effectivement violées (vérifié aussi par le script). Attention : ce dernier fait n'est pas en lui-même une réduction à la question non restreinte d'inversion. Celle-ci est traitée séparément au §4.

## 3. Quotient exact des degrés de liberté artificiels

Considérons maintenant les systèmes affines généraux M_R r=u, M_B b=v, sur un même corps K (F₂ suffit ici), avec la condition r_i b_i=0. Noter a_i la colonne i de M_R, c_i la colonne i de M_B. Grouper les indices en classes C selon l'égalité du couple (a_i,c_i).

**Théorème 3.** Introduire deux sommes par classe, R_C=Σ_{i∈C}r_i et B_C=Σ_{i∈C}b_i. Le problème est équivalent à

    Σ_C a_C R_C=u,      Σ_C c_C B_C=v,
    R_C B_C=0 seulement pour les classes de taille un.    (3)

Preuve. Une solution initiale donne (3) en sommant. Réciproquement, une classe singleton reçoit directement R_C,B_C ; ils sont disjoints. Si |C|≥2, donner R_C à un indice de la classe pour le rouge, B_C à un autre pour le bleu, toutes les autres coordonnées nulles. Cela fonctionne pour n'importe quelles sommes et préserve exactement les deux systèmes, sans conflit. ∎

Il est crucial de grouper selon **les deux** colonnes, avec toutes les lignes de restriction (par exemple les zéros imposés aux lignes de l'autre couleur). Il n'est pas légitime de grouper selon la seule incidence si les contraintes supplémentaires distinguent les indices.

Soit I l'ensemble des classes singleton. Éliminer par Gauss les variables libres des classes non singleton, séparément dans chaque couleur. Noter P_R,P_B les images affines sur I des deux espaces de solutions de (3). Si un espace est vide, rejeter. Sinon ces images et leurs dimensions e_R,e_B se calculent en temps polynomial à partir d'une solution particulière et d'une base du noyau, par projection de cette base et élimination. Il est également possible d'écarter de I toute coordonnée identiquement nulle dans l'une des deux images, puis de reprojeter : à ces coordonnées l'exclusion est automatique pour tout relèvement.

L'algorithme exact énumère la plus petite des deux images et, pour chaque point, teste par Gauss si l'autre image contient un point nul sur son support dans I. Les préimages des deux points se calculent séparément par Gauss, puis le procédé de la preuve relève les classes non singleton. Le coût est

    |K|^{min(e_R,e_B)} poly(taille de l'entrée),

au lieu de |K|^{min(k_R,k_B)} poly(taille) pour les nullités originales. Pour des systèmes binaires il s'agit de 2^{min(e_R,e_B)}. Il n'y a pas de garantie que les dimensions projetées soient logarithmiques sur toutes les instances de la réduction NP-complète.

### 3.1. Application aux paires p,q du remplissage

Dans la régularisation de l'incrément 07 (et du §2.1), p,q ont exactement les mêmes colonnes pour les deux systèmes, y compris les restrictions : ils ne rencontrent que des lignes de cible I, et les rencontrent ensemble. Les deux sommes sont donc libres. L'élimination des sommes de cette paire ne laisse que l'égalité des valeurs de v dans les quatre copies, pour chaque couleur. Après identification des copies, les équations et exclusions sont celles de J. Le remplissage peut être supprimé sans aucun branchement, bien que ses paires soient responsables de la borne de nullité ≥n/6 par couleur de l'incrément 07. L'égalité des occurrences peut ensuite également être utilisée pour retourner aux gadgets initiaux.

Cette observation évite de confondre « beaucoup de variables libres » et « beaucoup d'interactions qui demandent un choix ». Elle ne supprime pas le choix des littéraux dans les gadgets SAT d'origine. En particulier, elle ne réfute ni ne démontre la borne sur le solveur par conflits des pigeons : celle-ci concerne un algorithme précis dont le code complet n'a pas été fourni à ce tour.

## 4. Pont distinct vers l'inversion du vécu sans diagonale

Le §2 ne traite que l'existence d'un bon certificat à diagonale imposée. Pour rendre l'obstruction de réparation valable pour **l'appartenance à l'image du host map elle-même**, il faut une réduction différente. On peut utiliser exactement les gadgets de présence de clauses du dépôt :

`HOST-MAP.md` §1.12, « On designed hosts the target is NP-complete », version de la PR #56 au commit `2051f2c6f07222ee51dbccf230c157b6daad3d4d` : https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/2051f2c6f07222ee51dbccf230c157b6daad3d4d/learning-manufacture/last-gate/HOST-MAP.md#112-designed-hosts-magnification-locality

On utilise ses propriétés explicites : hôte simple uniforme H_N pour N variables ; variables booléennes e,a ; un gadget de taille constante par clause potentielle avec un seul second membre commuté entre clause absente/présente ; chaque affectation booléenne satisfaisante se prolonge en un témoin de groupe. Ces gadgets et le pont sont décrits dans le dépôt et en partie en Lean (`ClauseGadget`, `DesignedGadgets`). Je prends leurs propriétés comme hypothèses établies par ces preuves, sans les réarbitrer ici.

Construire ψ de §1, et ψ⁻ obtenue en supprimant sa seule clause fausse sous x⁰. La formule ψ⁻ est satisfaisable par x⁰ connu. Construire le mot Y⁻ de la réduction ainsi que le témoin Z⁻. Ce dernier se calcule en temps polynomial sans oracle SAT : fixer les lettres booléennes aux valeurs x⁰ et chercher les extensions des gadgets de taille constante, séparément sur leurs auxiliaires frais ; les constantes et les domaines se prolongent aussi localement. Les contraintes de présence sont donc vérifiées. Les deux mots Y⁻ et Y⁺ (ce dernier encode ψ) ne diffèrent qu'en un seul second membre. Par conséquent

    d_H(F_H(Z⁻),Y⁺)=1,
    Y⁺∈Im F_H ⇔ ψ est satisfaisable ⇔ φ est satisfaisable.

L'entrée contient l'hôte H, le mot Y⁺, et le témoin approché Z⁻. Elle est construite uniformément en temps polynomial. Le cas NO ne possède aucun témoin de groupe, même si on permet une diagonale arbitraire ou si on oublie complètement la relaxation matricielle.

### 4.1. Degré quatre pour des équations de groupe, indépendamment des corrections linéarisées

Il faut vérifier la régularisation avec les **produits de groupe**, et non recycler sans justification les égalités additives du §2.1. Partir d'un hôte simple de triples à variables distinctes. Pour chaque sommet v, remplacer ses occurrences par des copies distinctes v_i. Entre deux copies successives, imposer l'égalité par deux lignes (v_i,p_i,q_i) et (v_{i+1},p_i,q_i), chacune de cible e, avec p_i,q_i frais. Elles forcent v_i=v_{i+1} par annulation, et toute valeur commune se prolonge avec p_i=v_i^{-1}, q_i=e. Les sommets d'occurrence ont degré ≤3, les deux auxiliaires degré 2. Les supports sont distincts. L'extension d'un témoin de groupe exact ou approché par cette procédure conserve le nombre de violations sur les lignes originales et n'en introduit aucune sur les nouvelles égalités. Cette construction est uniforme et linéaire en le nombre d'occurrences.

Faire quatre copies de cet hôte de degré ≤3 et combler chaque place manquante par les quatre lignes (v^(k),p,q) de cible e, k=1,...,4, avec p,q frais. Comme précédemment l'hôte est simple et 4-régulier. Toute solution se restreint à une des copies, et une solution originale se prolonge en donnant les mêmes lettres aux quatre copies, p=v^{-1},q=e. De même prolonger Z⁻ sur les quatre copies. Les quatre sorties correspondant à la seule ligne changée Y⁻→Y⁺ sont les seules violées ; les nouvelles égalités et lignes de remplissage sont vérifiées exactement. Les quatre copies de cette ligne ont des supports distincts. La propriété du certificat approché et la satisfaisabilité sont préservées, la taille reste polynomiale. Cette preuve ne suppose ni une diagonale identité ni un certificat matriciel.

**Théorème 4 (given gadgets §1.12).** Le problème suivant est NP-complet, même sur des hôtes A₅ simples 3-uniformes 4-réguliers construits : étant donnés H,Y et une affectation W∈A₅^n avec d_H(F_H(W),Y)≤4, décider si Y appartient à Im F_H. Sans la régularité, la réduction a distance exactement un. La promesse sur W est vérifiable en temps polynomial ; on peut donc définir un langage ordinaire rejetant les entrées qui ne la respectent pas. NP membership : une affectation exacte est un certificat de taille O(n), vérifiable en temps polynomial en la taille de H,Y. La réduction ci-dessus donne la dureté. ∎

**Corollaire.** Un algorithme uniforme qui retrouve un vrai témoin sur *toutes* les entrées satisfaisables de cette classe (H,Y,W) en temps polynomial, même s'il n'est pas tenu de répondre correctement sur les NON, impliquerait P=NP. En effet, on peut le couper après la borne polynomiale annoncée sur les OUI et vérifier tout témoin retourné. Sur les NON, aucun témoin n'est valide. Réciproquement, P=NP permet la reconstruction par autoréduction en fixant les lettres une à une. Cette équivalence est une cible exacte pour la question de réparation universelle, mais ne la résout pas.

### 4.2. Pourquoi la rigidité robuste n'est pas contredite

Une affectation qui viole quatre lignes d'un hôte construit peut être très éloignée de tout vrai témoin. Le commutateur s=0→s=1 est justement destiné à coupler ce changement global à une seule sortie de présence. De plus, les constructions de séparation des occurrences et de remplissage contiennent des paires et des stopping sets de petite taille ; elles ne satisfont pas les hypothèses d'expansion à 11/4 de notre théorème de rigidité robuste. Celui-ci est aussi un énoncé sur une grande fraction de témoins plantés, pas sur tout mot adverse. Ainsi le mécanisme de réparation de R sur des bons hôtes ne fournit pas un algorithme universel de réparation dans le régime du théorème 4.

## 5. Contrôles effectués

Le programme autonome `Kernel-R-increment-08-repair-check.py` a été exécuté. Il contient le commutateur booléen, les gadgets rouge/bleu, la séparation des occurrences et le remplissage coloré, et vérifie exactement les relations matricielles locales sur F₂⊂F₄. Il teste les 256 sous-ensembles des huit clauses signées sur trois variables distinctes. Pour chaque formule, la satisfaisabilité de ψ est contrôlée par énumération booléenne (aucune prétention d'algorithme général efficace), puis le certificat fourni est vérifié sur l'hôte régularisé ; pour les cas SAT, une extension d'un témoin est également vérifiée. Le cas NON après régularisation est justifié par la preuve de restriction, pas par l'énumération de toutes les corrections de l'hôte final. Les vérifications locales sont mises en cache pour des configurations locales identiques. Le script compare également par énumération le problème à supports disjoints et son quotient sur 1 200 petits systèmes aléatoires (graine 20261211).

Sortie réellement obtenue :

```
256 switch formulas: 255 SAT, 1 UNSAT; all agree with original SAT.
All supplied certificates: 1 conflict before and after splitting, 4 after regularization.
1804288 regularized triples checked on supplied certificates; max n=8550.
Approximate group witnesses: violations histogram {16: 256}.
All SAT witnesses checked, including all 15 local identities.
1200 random small affine-system quotient equivalences checked by enumeration.
```

La preuve §4 utilisant les gadgets de présence de la section 1.12 est sur papier. Elle est distincte du contrôle informatique du gadget à diagonale identité ; le script ne teste pas la construction complète de `ClauseGadget`. Aucun audit Lean nouveau n'est revendiqué.

## 6. Conclusion : confrontation des deux routes

Le contre-test des pigeons communiqué par Nicolas exclut une stratégie de recherche particulière s'il est validé. Nos résultats excluent une autre justification générique : « il suffit de commencer avec très peu de conflits/violations » ne rend pas le problème facile sans un théorème additionnel sur l'hôte ou la structure des systèmes. À l'inverse, les grandes nullités créées artificiellement par des paires se quotientent exactement, donc il ne faut pas les compter comme autant de choix nécessaires à la recherche.

La question universelle restante peut être formulée très directement comme la réparation d'une affectation de groupe violant au plus quatre équations sur les hôtes construits de §4. La question de l'inversion approchée sur hôtes aléatoires reste différente : nos propriétés de rigidité, de petite nullité et de propagation y donnent des algorithmes dans leurs domaines de validité, mais ne fournissent pas encore un algorithme qui produit les graines ou les diagonales requises depuis Y. Nous n'avons aucune preuve d'une borne pour tout algorithme polynomial, ni d'un algorithme polynomial universel. Pas de revendication d'originalité bibliographique.
