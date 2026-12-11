# Kernel-R — incrément 11 : cycles, copie et plafond du fond rigide

11 décembre 2026. **Note pour arbitrage ; ni P=NP ni P≠NP démontré.** Réponse à la proposition de Nicolas de placer des programmes de mots dans des régions cycliques d'un bon hôte aléatoire, afin d'obtenir des portes de copie et une réduction de SAT. Le résultat principal est une obstruction déterministe à cette extension particulière : le fond rigide de §3.3‴ et l'expansion de §3.8 imposent ensemble un circuit NC¹ pour toutes les régions fermées sous-linéaires. Cela ne décide pas la difficulté de l'image complète. Aucune indépendance des holonomies n'est supposée.

## 0. Références et hypothèses

On utilise les résultats du dépôt au commit fusionné de la PR #56 :

- [HOST-MAP.md, commit 62b52ae](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md), §3.3‴, Theorem R (uniform rigidity), définition d'une région fermée, construction des programmes de mots ; §3.7, expansion (1) ; §3.8, rigidité robuste ; §§1.7 et 1.13, stopping sets et définition de E_H.
- [PR #57, arbitrage 10](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1b0e3778e4955ea911b05f54c2faf002a77c2882/learning-manufacture/last-gate/research-notes/2026-12-11-rank-two/arbitrage-10-isolement-holonomie.md), critère d'holonomie à support et ensemble d'exceptions fixés.

Soit H un hôte simple 3-uniforme 4-régulier ordonné, n variables et m=4n/3 lignes. G=A5, de taille 60. On suppose les propriétés suivantes, qui sont énoncées sur les bons hôtes aléatoires dans les références :

(E) Pour tout D de taille au plus κn, |N(D)|≥11|D|/4, avec κ>0 fixe à l'échelle asymptotique. Donc |∂₁D|≥2|N(D)|−4|D|≥3|D|/2. Ici ∂₁D est l'ensemble des lignes ayant exactement une variable dans D.

(R) Pour ε>0 fixé et chaque région fermée U d'au plus n^(1−ε) lignes, toute affectation des variables non intérieures compatible avec les sorties identité hors U est constante g, avec g³=e. Les constantes possibles sont au nombre de 21 dans A5. C'est l'hypothèse exacte du théorème R, pas la rigidité plantée moyenne ni une hypothèse sur l'absence de cycles de U.

Une région U est fermée lorsque toute variable rencontrée par U a exactement une ou quatre de ses lignes dans U. Les variables intérieures I(U) ont leurs quatre lignes dans U. Les autres variables forment V' (bord et extérieur). Les lignes de H\U ne rencontrent pas I(U). Tous les résultats de cette note sont déterministes sous les hypothèses indiquées. Pour le transfert w.h.p. aux hôtes aléatoires, on prend l'intersection des événements uniformes (E) et (R) du dépôt, sans nouvelle union sur les régions ou sur les données du programme. Nous ne refaisons pas ici leurs premiers moments.

## 1. Reconstruction parallèle, sans hypothèse d'arbre

**Théorème 1.** Sous (E), si |I(U)|≤κn, alors pour toute affectation fixée des variables V', il existe un circuit booléen de taille O(n+m) et profondeur O(log(n+1)) qui, étant donnés les seconds membres de toutes les lignes, reconstruit l'unique témoin compatible avec cette affectation s'il existe, et rejette sinon. Si l'extérieur est une constante fixée, le même circuit n'a besoin que des seconds membres dans U pour la reconstruction, et peut limiter le coût de vérification à ceux qui ne sont pas connus satisfaits. Le circuit peut être construit en temps polynomial à partir de H,U. Tous les coûts sont en base booléenne à fan-in deux, alphabet G de taille fixe, avec une représentation one-hot ou une représentation binaire fixe et contrôlée.

Preuve. Initialiser D=I(U). Tant que D est non vide, chaque ligne de ∂₁D donne la valeur d'une unique variable de D par la propriété latine. Pour une ligne ordonnée (a,b,c) de second membre y, les trois possibilités sont respectivement

    z_a = y z_c^(-1) z_b^(-1),
    z_b = z_a^(-1) y z_c^(-1),
    z_c = z_b^(-1) z_a^(-1) y.

Toutes les autres variables de cette ligne ont été déterminées aux tours précédents ou sont données sur V'. Chaque variable de D a au plus quatre lignes qui la déterminent. Ainsi l'ensemble P(D) des variables déterminables à ce tour a taille au moins |∂₁D|/4≥3|D|/8. Définir D_next=D\P(D). On obtient

    |D_next|≤(5/8)|D|.

Calculer en parallèle une valeur par variable de P(D), en choisissant une de ses lignes déterminantes (choix fixé à partir de H,U, indépendamment de y). Répéter. Au plus O(log(n+1)) tours suffisent, car D ne croît pas, reste dans le domaine de (E), et sa taille décroît géométriquement. Chaque variable intérieure est calculée une seule fois ; une inversion ou multiplication du groupe fini a un circuit de taille et profondeur constantes. Le total de portes pour ces calculs est O(|I(U)|), avec fan-out libre. Aucun test intermédiaire de cohérence n'est indispensable. Vérifier à la fin toutes les lignes, au moyen de O(m) portes locales et d'une conjonction équilibrée de profondeur O(log(m+1)). Si un témoin compatible existait, par induction sur les tours chacune de ses lettres coïnciderait avec la lettre calculée, donc la vérification réussirait. Si elle réussit, le candidat calculé est un témoin. Cela établit à la fois unicité conditionnelle et exactitude. ∎

Le calendrier des calculs est purement combinatoire, identique pour tous les seconds membres. Il est donc légitime de l'utiliser dans un circuit non uniforme pour un hôte fixé, ou de le calculer en temps polynomial à partir de la description d'un hôte. On ne prétend pas ici que la construction de ce calendrier, lorsque H,U font partie de l'entrée, est elle-même DLOGTIME-uniforme NC¹. Aucun besoin d'énumérer les holonomies, de supposer qu'elles sont indépendantes, ni de faire des tests de groupes résolubles.

## 2. Conséquence pour toutes les régions fermées sous-linéaires sur le fond de §3.3‴

**Corollaire 2.** Sous (E) et (R), pour ε>0 fixe et n suffisamment grand, pour chaque région fermée U de taille ≤n^(1−ε), l'appartenance à Im F_H restreinte aux mots y tels que y_j=e hors U possède un circuit de taille O(n) et profondeur O(log n). Le même résultat vaut pour Im F_H\E_H, où E_H est l'ensemble des mots possédant au moins un témoin entièrement contenu dans un sous-groupe propre de A5.

Preuve. Les 4|I(U)| incidences intérieures sont parmi les 3|U| incidences de U. Donc |I(U)|≤3|U|/4≤(3/4)n^(1−ε)≤κn pour n assez grand. Par (R), toute solution hors de U doit fixer toutes les lettres de V' à l'un des 21 g tels que g³=e. Évaluer le circuit du théorème 1 pour chaque g. La disjonction des 21 succès décide exactement Im F_H sur la restriction. Il y a au plus 21 témoins complets, un par g, et le nombre peut être plus petit. Aucun killer n'est nécessaire pour cette décision : les 21 branches se vérifient. Des killers peuvent servir à ne conserver que g=e, comme dans la construction originale.

Pour E_H, sur chaque branche acceptée, tester si toutes les lettres du candidat appartiennent à l'un des 21 sous-groupes maximaux. Il s'agit de tests locaux suivis de conjonctions équilibrées. Tout sous-groupe propre est contenu dans un maximal ; l'existence d'une branche acceptée avec ce test est exactement E_H. Combiner les deux décisions par AND/NOT pour Im F_H\E_H. Tous ces ajouts ont taille O(n), profondeur O(log n). ∎

**Conséquence pour les projections.** Pour toute projection π dont les mots publics ont le même fond identité hors d'une région fermée sous-linéaire U (U peut dépendre de l'hôte et du problème à réduire, mais pas de l'entrée x), le langage x↦[π(x)∈Im F_H] appartient à NC¹ non uniforme, si n est polynomial en la longueur de x. Idem pour Im F_H\E_H. Cela vaut même si l'on répartit les entrées sur de nombreuses régions et si leur union est une région fermée de la taille indiquée. La composition des projections et du circuit conserve profondeur logarithmique et taille polynomiale. Par conséquent une réduction de 3-SAT de cette forme entraînerait NP⊆NC¹ (non uniforme), et donc NP⊆P/poly. Une réduction P-dure de cette forme entraînerait P⊆NC¹ non uniforme. Ce sont des conséquences conditionnelles, pas une preuve inconditionnelle que de telles réductions n'existent pas. En particulier, la méthode du fond rigide sous-linéaire ne fournit pas un dépassement prouvé de NC¹.

Le corollaire n'utilise pas spécifiquement A5 pour le peeling. Pour tout groupe fini fixe vérifiant un analogue de (R), la décision d'image sur ce fond possède la même borne. L'ajout d'une exclusion de sous-groupes propres utilise seulement leur nombre constant. On peut généraliser à un fond admettant une liste polynomiale de configurations extérieures connues (ou incorporées au circuit) : autant de copies du circuit du théorème 1, une disjonction équilibrée, toujours taille polynomiale et profondeur O(log n). Cette généralisation n'affirme pas que l'on peut produire une telle liste à partir de données extérieures variables.

## 3. Deux cycles indépendants : obstruction combinatoire même sans expansion

Il est utile de distinguer « exactement deux cycles indépendants » (rang cyclomatique 2 du graphe d'incidence de U) et « au moins deux cycles ». Le diamètre O(log n) ne borne ni la taille d'une région ni son rang cyclomatique. Sur un expanseur, une région macroscopique peut elle-même avoir diamètre logarithmique.

Fixons une région fermée U, avec valeurs extérieures déjà données. Écrivons β(U)=|E_inc|−|V_inc|+c pour le rang cyclomatique du graphe d'incidence de U, où c est le nombre de composantes. Pour D⊆I(U), son sous-graphe d'incidence J_D comprend les d=|D| variables, toutes leurs |N(D)| lignes et exactement 4d arêtes. Si D est non vide, son rang cyclomatique est

    β(J_D)=3d−|N(D)|+c_D ≤ β(U).

L'inégalité suit du fait que J_D est un sous-graphe : l'espace des cycles d'un sous-graphe s'injecte dans celui du graphe.

**Lemme 3.** Si β(U)≤2, tout D non vide contient une variable déterminable par une ligne qui ne rencontre D qu'une fois ; le peeling se termine, et même en O(log(n+1)) tours parallèles, sans utiliser (E).

Preuve. Pour d=1, les quatre lignes de l'unique variable la déterminent. Pour d≥2, c_D≥1 donne |N(D)|≥3d−1. Par double comptage |∂₁D|≥2|N(D)|−4d≥2d−2≥d. Au moins d/4 variables sont déterminables. Répéter donne la décroissance géométrique (3/4). ∎

Autre lecture : si D est un stopping set, 4d≥2|N(D)|, donc β(J_D)≥d+c_D. Une région à deux cycles ne peut héberger un stopping set d'au moins deux variables, et un singleton n'en est jamais un. Elle ne contient donc aucun degré de liberté interne avec bord fixé. Le lemme vaut même sur un hôte construit simple, à condition que les variables intérieures soient bien de degré quatre dans U et les autres lettres fixées.

**Corollaire 4 (peu de cycles).** Avec β(U)=q arbitraire et l'extérieur fixé, décider l'existence d'un témoin dans U peut se faire par un circuit de taille O(60^q poly(n+m)), profondeur O(log(n+m)+q). Choisir un arbre couvrant dans chaque composante du graphe d'incidence de U. Pour chacune des q arêtes hors forêt, choisir son extrémité variable ; elle est intérieure, puisque les variables de bord ont degré un et qu'une arête hors forêt ne touche pas un sommet de degré un. Pinner (énumérer) les valeurs des au plus q variables ainsi choisies. Après leur suppression du graphe d'incidence, tout sous-graphe restant est une forêt, puisque toutes les arêtes hors forêt ont été supprimées. Pour chaque résidu D des variables encore inconnues, J_D est alors une forêt, β(J_D)=0 et |N(D)|=3d+c_D. Le peeling donne une décroissance géométrique (au moins d/2 variables déterminables à chaque tour). Vérifier chaque candidat et agréger les 60^q branches par un OU équilibré. Le calendrier de peeling est fixé indépendamment des valeurs pinnées. Il est également possible de lister tous les témoins, en dédupliquant si nécessaire. Pour q=O(log n), cela reste NC¹ non uniforme. L'existence d'une liste de l'extérieur ou d'un fond rigide pour les grandes régions n'est pas fournie par ce corollaire.

## 4. Holonomie et copie : ce que le filtre démontre exactement

### 4.1. Les 21 maximaux

Le groupe A5 possède les 21 sous-groupes maximaux énumérés dans §1.13 : les cinq normalisateurs des V4, les dix normalisateurs des C3 et les six normalisateurs des C5 (types A4, S3, D5). Chacun est résoluble ; tout sous-groupe propre est contenu dans l'un d'eux. Pour le filtre de l'arbitrage 10, à support D et exceptions T fixés, soit K_C≤A5 le groupe engendré par les holonomies des cycles fondamentaux d'une composante C du graphe de transport. Les étiquettes de Sylow cohérentes existent exactement quand

    ∀C, ∃P Sylow de A5 : K_C⊆N_G(P)
    ⇔ ∀C, K_C est propre
    ⇔ ∀C, K_C est résoluble.

Ce corollaire du critère de transport est exact. Un seul cycle indépendant produit un groupe d'holonomie cyclique, donc propre ; deux cycles peuvent engendrer A5, mais ce n'est pas imposé par leur seule présence. Cette équivalence est une assertion sur les **étiquettes** de corrections localement commutatives, pas sur l'existence de corrections non nulles dont les sommes et produits conviennent. Même quand les étiquettes existent, l'assemblage des supports et les conditions de non-annulation ne sont pas, en général, éliminés par Gauss. E_H concerne des témoins entièrement contenus dans un même sous-groupe propre de G, ce qui n'est pas équivalent à la résolubilité d'un groupe d'holonomie à support donné. Ne pas transférer sans argument l'algorithme de E_H à ce problème.

### 4.2. Non-résolubilité n'est pas une porte de copie pour les transports conjugués

Si la copie recherchée transporte une lettre libre x par conjugaison le long des arêtes, chaque cycle impose x=Ad(h)(x), h son holonomie basée à la racine. Les valeurs de x autorisées sont donc C_G(K_C). Lorsque deux holonomies engendrent A5, C_G(K_C)=Z(A5)={e}. Elles éliminent toute liberté non triviale de cette lettre, plutôt que de créer une porte de copie. De même, dans le filtre des Sylow, K_C=A5 interdit toutes les étiquettes de corrections commutatives.

Cette observation n'est valable que pour les transports par conjugaison ou pour les étiquettes de l'arbitrage 10 ; des équations générales reliant des lettres peuvent induire des transformations de la forme x↦L x^{±1} R, voire des relations à plus de deux lettres libres. On ne peut pas identifier leurs holonomies à celles du filtre sans preuve. La non-résolubilité du groupe engendré par des holonomies ne constitue donc pas, à elle seule, une condition de copie de lettres libres.

### 4.3. Un cycle peut copier dans un gadget ouvert

Exemple élémentaire, pas une région fermée 4-régulière : quatre variables de port x_0,...,x_3, quatre auxiliaires distincts déjà fixés à e, et les quatre triples (x_i,x_{i+1 mod 4},c_i) de cible e. Le graphe d'incidence a exactement un cycle indépendant. Les solutions sont x_0=x_2=g, x_1=x_3=g^(-1), pour tout g∈G. Ainsi la copie x_2=x_0 est exacte et permet les 60 valeurs. Les variables x_i n'ont que deux de leurs lignes dans ce gadget : l'exemple ne prétend pas s'insérer dans le fond rigide du dépôt sans satisfaire les autres lignes.

Il faut donc distinguer : (i) copier une valeur déterminée par les bits d'entrée ; (ii) imposer une relation bijective entre deux ports laissés libres par la région, sans garantir l'extension au reste de H ; (iii) créer un degré de liberté interne pour les témoins à seconds membres et extérieur fixés. (i) est compatible avec le théorème 1, (ii) peut déjà se produire avec un cycle, (iii) est exclu dans une petite région fermée. Le lemme demandé, s'il exige des ports libres de type (iii) et des holonomies de conjugaison générant A5, est donc impossible sous ces hypothèses. Si le mot « copie » ne signifie que (i), les arguments précédents n'en excluent pas l'existence ; ils excluent le gain de complexité annoncé sous le fond rigide sous-linéaire.

## 5. Taille minimale d'une région qui laisse un véritable choix de vécu

Supposons l'extérieur fixé, et deux témoins distincts pour le même mot public complet. Leur ensemble D de désaccord est contenu dans I(U). Toute ligne rencontrant D exactement une fois changerait nécessairement de produit, donc D est un stopping set. La même propriété caractérise tout résidu non vide à la fin du peeling.

Sur les bons hôtes possédant la borne conservatrice de §1.13, aucun stopping set non vide de taille ≤0,45n. Un tel D doit donc satisfaire |D|>0,45n. Comme les 4|D| incidences de D sont dans U, on a

    |U|≥4|D|/3 > 0,45m.

Ainsi, pour obtenir du véritable non-déterminisme **avec bord fixé** sur ces hôtes, il faut une région couvrant plus de 45 % des contraintes. Cette conclusion est conditionnelle à la borne des stopping sets du dépôt ; elle n'utilise pas de modèle aléatoire des holonomies. À défaut de cette borne plus forte, l'expansion (E) donne déjà une région de taille linéaire en n. Noter que deux témoins distincts ne sont pas nécessaires à toute réduction de SAT ; cette borne exclut les gadgets qui ont réellement besoin de plusieurs complétions pour des seconds membres et un bord fixés. Elle n'est pas une borne pour toutes les réductions possibles.

## 6. Portée et prochaine cible

- Sur les hôtes aléatoires, le fond R de §3.3‴ neutralise les régions fermées sous-linéaires, arbres ou cycliques, au sens précis du corollaire 2. La preuve repose sur la contraction du nombre de variables non déterminées, pas sur le nombre de cycles.
- Pour exactement deux cycles indépendants, le lemme 3 élimine même le besoin d'expansion dès que l'extérieur est donné. Une holonomie de conjugaison égale à A5 tue les ports libres au lieu de les copier.
- Il est possible qu'une réduction de SAT sur des hôtes aléatoires utilise une région macroscopique et un fond différent, ou des variables de bord réellement libres et corrélées. Le résultat ne l'exclut pas. La première question constructive précise devient : obtenir une région fermée macroscopique avec un noyau de peeling non vide et un contrôle exploitable du reste, sans que le fond impose déjà toutes les variables du noyau ; ou construire un fond différent dont les frontières encodent de vrais choix. Il faut ensuite prouver les gadgets et la projection uniforme ou non uniforme souhaitée. Un simple fan-out local ne suffit pas à ce programme.
- La NP-dureté par projections sur des hôtes aléatoires, si elle est démontrée avec un blow-up polynomial et les bons quantificateurs, donnerait une implication de NP non inclus dans P/poly vers une borne d'image sur cette famille ; l'autre implication vient de l'appartenance de la décision d'image à NP. Elle ne prouverait pas la séparation elle-même, et ne transférerait pas automatiquement les garanties en moyenne sur témoins plantés aux sorties adversariales de la réduction.

Statut : nouvelles preuves déterministes sur papier, dépendant des propriétés d'hôtes du dépôt explicitement citées ; pas de nouvelle compilation Lean, de simulation ni de modification GitHub. La conjecture de NP-dureté sur hôtes aléatoires et P contre NP restent ouvertes. Le résultat principal ne se veut pas une revendication d'originalité bibliographique.
