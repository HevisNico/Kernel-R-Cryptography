# Kernel-R — incrément 09 : un commutateur linéaire et une barrière d'augmentation

11 décembre 2026. **Note pour arbitrage ; P contre NP reste ouvert.**

Ce texte complète les incréments 07 et 08, archivés dans la [PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57). Il traite uniquement le problème abstrait de deux espaces affines binaires à supports disjoints. Il ne prétend pas établir de nouveaux résultats sur les hôtes aléatoires ni une nouvelle régularisation des gadgets de groupe. Les arguments sont déterministes, sur papier. Aucune simulation ni compilation Lean n'a été effectuée dans cette passe.

## 1. Réduction directe du problème général à un seul conflit initial

Soient A ∈ F₂^{p×n}, B ∈ F₂^{q×n}, u ∈ F₂^p, v ∈ F₂^q. On demande si existent r,b ∈ F₂^n tels que

    A r = u,   B b = v,   r_i b_i = 0 pour tout i.             (1)

Supposons B b = v soluble et calculons b₀ par Gauss. Ajouter une coordonnée par couleur, notée s (rouge) et t (bleue), au même indice n+1. Poser

    A r + u s = u,
    B b = v,
    t = 1.                                                     (2)

Les deux nouveaux systèmes ont des solutions connues : (0,1) et (b₀,1). Leurs supports se rencontrent **exactement** en n+1. La coordonnée bleue t est même forcée dans toutes les solutions du système bleu.

Imposer la disjonction des supports de (r,s) et (b,t) impose st=0. Comme t=1, s=0, et les systèmes (2) deviennent précisément (1). Réciproquement, toute solution (r,b) de (1) se prolonge en ((r,0),(b,1)). Il y a donc bijection entre les ensembles de solutions compatibles, et pas seulement préservation de l'existence.

La construction ajoute une colonne u au système rouge, et une ligne et une colonne au système bleu. Elle ne demande que Gauss sur B b=v. Si B b=v est inconsistant, on peut rejeter directement et, pour une réduction many-one totale, retourner l'instance constante à un seul indice r=t=1, avec les deux vecteurs (1) fournis, qui possède un conflit et aucune paire compatible.

**Corollaire.** Le problème avec une paire de solutions fournie dont les supports se rencontrent en un indice est polynomialement équivalent au problème sans paire fournie. Cela reste vrai si le vecteur rouge fourni est de poids exactement un et si le bit bleu du seul conflit est forcé. Une procédure uniforme de réparation de tout conflit unique ne serait donc pas seulement une heuristique sur des instances proches : elle résoudrait le problème général.

## 2. NP-complétude abstraite, indépendante des gadgets matriciels

Pour rendre la conséquence indépendante de l'arbitrage des parties A₅ des incréments précédents, voici une réduction directe de 3-SAT à (1).

Pour chaque variable booléenne x_k, introduire une coordonnée k. Pour chaque occurrence j,l d'un littéral dans une clause j, introduire une coordonnée distincte (j,l). Les deux couleurs utilisent ces mêmes coordonnées. Poser dans le système rouge

    r_{j,l} = 1 + r_k   si le littéral est x_k,
    r_{j,l} = r_k       si le littéral est ¬x_k.

Le bit rouge d'une occurrence indique sa fausseté. Ces relations sont affines sur F₂. Dans le système bleu, imposer b_k=0 pour les coordonnées des variables, et, pour chaque clause de trois littéraux,

    b_{j,1} + b_{j,2} + b_{j,3} = 1.

Il existe donc au moins une occurrence bleue par clause. La disjonction r_{j,l} b_{j,l}=0 force chaque occurrence choisie à être vraie. Toute paire compatible fournit une affectation satisfaisante x_k=r_k. Inversement, toute affectation satisfaisante fournit un r, et on obtient b en choisissant exactement un littéral vrai par clause.

Les deux systèmes sont séparément solubles, quel que soit le statut SAT de la formule. On applique ensuite la transformation de §1. La taille est polynomiale en la longueur de la formule. Le problème avec un conflit initial est dans NP : on vérifie la paire initiale annoncée et un certificat compatible par multiplication matricielle et inspection des supports. Il est donc NP-complet, même avec les propriétés supplémentaires du corollaire de §1. Cette preuve ne requiert ni la classification locale des matrices de rang deux, ni la réalisation des systèmes par les triples de groupe. La dureté de ces dernières réalisations doit toujours être arbitrée séparément.

## 3. Une barrière exacte pour l'augmentation alternée

On peut se demander si un analogue de chemin augmentant, modifiant une seule couleur à la fois mais restant dans les espaces affines, supprime toujours le conflit sans en créer beaucoup d'autres.

Pour tout entier L≥2, prendre n=2L+1 indices : p, U={u₁,...,u_L}, V={v₁,...,v_L}. Noter 1_S le vecteur indicateur de S. Les deux espaces affines sont des droites :

    R = { r₀=1_{p∪U}, r₁=1_V },
    B = { b₀=1_{p∪V}, b₁=1_U }.

Les deux différences r₁+r₀, b₁+b₀ valent le vecteur tout-un. Les deux espaces ont donc le même noyau, de dimension un. On peut les réaliser par une même matrice M dont les lignes sont e_p+e_i (i≠p), avec les seconds membres M r₀ et M b₀ respectivement. Chaque ligne a exactement deux coefficients non nuls. Le noyau de M est la droite engendrée par le vecteur tout-un.

Les nombres de conflits sont exactement

    |supp(r₀)∩supp(b₀)| = 1,
    |supp(r₀)∩supp(b₁)| = L,
    |supp(r₁)∩supp(b₀)| = L,
    |supp(r₁)∩supp(b₁)| = 0.

La paire initiale est donc à un conflit et il existe une paire compatible. Pourtant, tout chemin de la paire initiale à la paire compatible qui remplace une seule couleur par étape, en conservant ses équations linéaires, passe par au moins L conflits. En particulier, une politique de meilleure réponse qui n'accepte que des mouvements non croissants pour le nombre de conflits reste bloquée dès la première étape.

Cette barrière est arbitrairement haute, même en présence d'un noyau commun de dimension un et de lignes à deux termes. **Elle ne donne aucune borne de temps générale** : énumérer les deux points de l'une des droites résout l'exemple immédiatement ; un changement simultané des deux couleurs suffit également. Elle répond uniquement à l'idée de réparation alternée à énergie monotone. Le contre-test des pigeons de Nicolas concerne un autre solveur et n'est pas réexaminé ici.

## 4. Conséquence exacte pour la question restante

L'incrément 08 n'a pas seulement isolé une classe particulière de problèmes à un conflit. La transformation de §1 montre que cette promesse peut être ajoutée à n'importe quelle instance des deux systèmes affines. Il n'y a pas de réduction de difficulté apportée par la seule connaissance du conflit, même si sa couleur bleue est forcée et si toute la correction rouge fournie tient en un seul bit.

Une réponse affirmative par un algorithme polynomial universel impliquerait P=NP par §2. Une preuve qu'aucun tel algorithme n'existe impliquerait P≠NP, puisque le langage est dans NP. Ni l'une ni l'autre n'est démontrée ici. La NP-complétude ne prouve pas une borne superpolynomiale ; la barrière de §3 ne contraint qu'une méthode alternée monotone. Il ne serait pas légitime d'interpréter ces deux résultats comme un progrès mesurable vers une preuve de l'une des deux séparations.

**Statut :** preuve autonome du problème abstrait à un conflit ; nouvel obstacle à une règle d'augmentation monotone. Les ponts matriciels et la distinction entre hôtes construits et aléatoires de la PR #57 restent inchangés. Aucun commit ni modification de la PR pour cet incrément.
