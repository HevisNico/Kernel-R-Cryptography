# Kernel-R — incrément 10 : réparer une ligne par trois relèvements de Sylow

11 décembre 2026. **Note pour arbitrage ; aucun résultat de résolution de P contre NP.** Nicolas propose de travailler à partir d'un ancien vécu complet W dont le mot public diffère du nouveau mot Y sur exactement une ligne, sans imposer de diagonale. Sa réduction à une seule ligne sur des hôtes simples 4-réguliers n'a pas été fournie en détail ; je ne la réarbitre pas ici. L'algorithme ci-dessous ne dépend pas de cette réduction. Il prolonge les incréments 05–06 de la [PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57), et distingue explicitement les réorganisations localement commutatives des réorganisations générales.

## 0. Résultats

1. Étant donné W, les transports des corrections relatives sont publics. Sur une ligne inchangée, le produit des corrections transportées vaut e. Pour A5, la condition « produit e et corrections deux à deux commutantes » se relève **exactement** en trois systèmes linéaires sur F2, F3 et F5, avec un support d'au plus un Sylow par variable.
2. Le comptage de l'incrément 06 s'applique à ces trois modules. Sur les hôtes aléatoires sans petits stopping sets, avec haute probabilité, leurs nullités sont bornées par des constantes simultanément pour tous les W. On peut donc énumérer en temps polynomial toutes les réparations d'une ligne dont les corrections transportées commutent sur toutes les autres lignes, y compris si W est adversarial et si les corrections ne sont pas des involutions.
3. On peut chercher exactement les réparations avec au plus b lignes inchangées non commutatives, par suppression de ces lignes dans les relèvements. Pour b fixé, l'algorithme est polynomial sur les mêmes hôtes typiques. Pour b variable, le coût explicite est donné au §4. Il vérifie toujours le véritable produit de groupe.
4. Un test de rang, polynomial même si les nullités sont grandes, exclut parfois toute réparation localement commutative. Un contre-exemple simple 4-régulier de six variables montre que ce test ne suffit pas pour l'inversion générale : il existe une réparation d'une seule ligne, mais toute réparation de ce port a sept lignes visibles non commutatives.

Ces résultats fournissent un algorithme effectif et un contre-test de son domaine. Ils ne fournissent pas un solveur polynomial universel. Le nombre de lignes publiques modifiées (ici une) ne borne pas le nombre de lignes qui doivent être réorganisées non commutativement.

## 1. Coordonnées relatives à l'ancien vécu

G=A5, H une liste de triples ordonnés (a,b,c) de variables distinctes. Fixer W∈G^n. Noter P_j=F_H(W)_j, et supposer Y_i=P_i pour i≠j*, Y_j*≠P_j*. Pour toute proposition Z, écrire Z_v=h_v W_v. Alors

    F_H(Z)_j P_j^(-1)
      = h_a Ad(W_a)(h_b) Ad(W_a W_b)(h_c),                (1)

avec Ad(g)(x)=g x g^(-1). Cela suit en insérant les inverses des préfixes de W. Les transports ne dépendent pas de Z.

Appelons une ligne visible « commutative pour la réparation Z » si les trois facteurs du membre droit de (1) commutent deux à deux. Sur une ligne visible satisfaite, il suffit de tester la commutation des deux premiers facteurs, puisque le troisième est l'inverse de leur produit. Une ligne visible non commutative doit avoir ses trois corrections non triviales : avec un facteur e, les deux autres sont inverses et commutent.

Toute réparation où tous les h_v sont des involutions ou e est commutative sur les lignes visibles, sans aucune hypothèse sur le résidu de la ligne modifiée. En effet, si trois éléments a,b,c d'ordre divisant deux vérifient abc=e, alors ab=c, (ab)^2=e, donc ab=ba et c commute avec eux. Le relèvement ci-dessous couvre ainsi le domaine de l'incrément 05 et davantage : il n'impose pas de résidu involutif sur la ligne modifiée.

## 2. Relèvement exact par Sylow

### 2.1. Modules

Dans A5, chaque élément non trivial a ordre 2, 3 ou 5. Son centralisateur est respectivement V4, C3 ou C5 (tailles 4, 3, 5), et c'est son unique Sylow. Il y a cinq Sylow 2, dix Sylow 3 et six Sylow 5. Deux éléments non triviaux commutent si et seulement s'ils appartiennent à un même Sylow. On peut vérifier ces faits par les types de cycles, ou par le calcul fini joint.

Pour p∈{2,3,5}, définir

    V_p = ⊕_{S ∈ Syl_p(G)} S,

chaque S étant considéré comme un espace vectoriel sur F_p (V4 est F2², C_p est F_p). Les dimensions d_p sont 10,10,6. La conjugaison par g permute les summands et agit sur chacun par un isomorphisme F_p-linéaire, donnant une représentation R_p:G→GL(V_p).

Encoder h∈G par E_p(h): si h a ordre p, placer h dans le summand de son unique Sylow, zéro ailleurs ; sinon E_p(h)=0. L'identité s'encode par zéro dans les trois modules. L'application E=(E_2,E_3,E_5) est injective. Son image est exactement l'ensemble des vecteurs qui possèdent au plus un summand de Sylow non nul, toutes caractéristiques confondues. Attention : le support par summands est la condition importante ; pour un Sylow 2, deux coordonnées F2 d'un même summand peuvent être non nulles. Pour chaque g et h,

    E_p(Ad(g)(h))=R_p(g)E_p(h).

### 2.2. Lemme local exact

**Lemme.** Pour a,b,c∈A5,

    [∀p, E_p(a)+E_p(b)+E_p(c)=0]
      ⇔ [abc=e et a,b,c commutent deux à deux].           (2)

Preuve. Dans le sens droite-gauche, tous les éléments non triviaux sont dans un même Sylow, où la loi est additive. La somme y est donc nulle, et les autres summands valent zéro. Dans le sens gauche-droite, un summand apparaissant exactement une fois ne pourrait pas avoir somme nulle. Comme il n'y a que trois termes au total, chaque nonzero doit appartenir à un même summand (ou tous valent zéro). Dans ce Sylow, la somme nulle équivaut au produit e. ∎

Il ne s'agit pas d'une linéarisation valable pour des produits arbitraires de A5. La preuve utilise le fait que chaque ligne a arité trois et que l'on impose la condition de support. Avec quatre termes ou plus, plusieurs summands distincts pourraient apparaître deux fois chacun ; le produit de groupe ordonné ne serait plus nécessairement e.

### 2.3. Les systèmes publics

Pour chaque p, définir

    (L_p(W) x)_j = x_a + R_p(W_a)x_b + R_p(W_a W_b)x_c,
    L_p(W): V_p^n → V_p^m.                              (3)

Pour un ensemble T de lignes visibles qu'on autorise à être non commutatives, noter E_T=T∪{j*}. Résoudre les trois systèmes homogènes L_p(W)|_{[m]\E_T} x=0. Imposer ensuite la condition de support d'au plus un Sylow par variable dans (x_2,x_3,x_5), décoder h, et vérifier F_H(hW)=Y sur **toutes** les lignes, y compris E_T.

**Théorème 1 (exactitude).** Les candidats ainsi obtenus et vérifiés sont exactement les réparations dont toutes les lignes visibles hors T sont commutatives. La preuve est immédiate par (1), (2) et l'équivariant E. Il n'est pas nécessaire de connaître à l'avance le support des variables modifiées. T porte sur les lignes à produit non commutatif, pas sur les variables erronées, et pas sur les lignes publiques modifiées.

## 3. Nullités simultanément bornées sur les hôtes aléatoires

Ce paragraphe adapte la preuve de l'incrément 06 au module V_p. Fixer un p, d=d_p et κ>0 tel que les hôtes aléatoires 3-uniformes 4-réguliers du dépôt n'aient avec haute probabilité aucun stopping set non vide de taille ≤κn. Ce dernier fait est l'hypothèse/propriété de HOST-MAP §1.13 et de l'incrément 06. Le conditionnement à la simplicité doit être traité comme dans le dépôt. On ne suppose pas W uniforme, ni W indépendant de H.

**Théorème 2.** Pour une constante K_p indépendante de n, avec probabilité 1-o(1) sur H, on a simultanément pour tous W∈A5^n

    dim_Fp ker L_p(W) ≤ K_p.                             (4)

Cela vaut simultanément pour les trois p par union finie.

Preuve. Un vecteur non nul du noyau a un support de blocs qui est un stopping set : un unique bloc non nul sur une ligne ne peut s'annuler après un transport inversible. Toute combinaison non nulle de vecteurs indépendants a donc un support de taille >κn.

Fixons h=4 ln60+1, ε=exp(-2h/κ), M=ceil(1/ε), t=dM+1. Si la nullité est ≥t, prendre t vecteurs indépendants x^(i) et colorer les sommets par c_v=(W_v,x_v^(1),...,x_v^(t)). L'alphabet est fixé, de taille 60 p^(dt). Si l'entropie H(ν) de la distribution empirique des couleurs est ≤h, la masse des atomes de fréquence <ε est ≤H(ν)/ln(1/ε)≤κ/2. Il y a au plus M atomes lourds. Imposer qu'une combinaison des t vecteurs s'annule sur ces atomes donne au plus dM équations scalaires. Une combinaison non nulle existe et est supportée sur ≤κn/2 sommets. Contradiction. Donc H(ν)>h.

Pour un triple admissible de couleurs, deux couleurs et la composante W de la troisième déterminent les t blocs manquants de manière unique, par (3). Cela vaut pour les trois positions. Si Q est le type ordonné des triples, de marginales Q_i, alors

    H(Q) ≤ (2/3)∑_i H(Q_i) + ln60 ≤ 2H(ν)+ln60,

car la moyenne des trois marginales vaut ν en degré quatre. Le premier moment par types du modèle de configuration (incrément 06, HOST-MAP §1.13) donne, pour ν,Q fixés,

    E[#coloriages de types ν,Q]
      ≤ exp(n[(4/3)H(Q)-3H(ν)] + O(log(n+1)))
      ≤ exp(-n/3 + O(log(n+1))).

Le terme O(log(n+1)) dépend de l'alphabet fixé. Une somme sur tous les types, en nombre polynomial en n pour cet alphabet, conserve cette borne. On a compté W dans les couleurs : aucune union par 60^n n'est à ajouter. Sur l'événement d'absence de petits stopping sets, un contre-exemple à (4) fournirait un tel coloriage. Prendre K_p=dM. La preuve du modèle de configuration et la simplicité concluent. ∎

Comme dans l'incrément 06, les constantes sont astronomiques et la preuve ne donne pas de garantie pratique aux tailles simulées. Ce n'est pas un théorème de nullité zéro. Il ne concerne pas automatiquement les hôtes construits de la réduction SAT. Il utilise seulement le module fini, les transports inversibles et le comptage ; il n'utilise pas la rigidité plantée ni la non-résolubilité comme hypothèse.

La suppression de q lignes peut augmenter la nullité d'au plus d_p q : on retire d_p lignes scalaires par bloc. En particulier, si T a taille b, la nullité du système poncturé est ≤K_p+d_p(b+1) sur ces hôtes, **simultanément pour tous T et W**. Il n'y a pas de nouvelle union probabiliste sur les suppressions.

## 4. Algorithme, coût et filtre polynomial

### 4.1. Énumération exacte

À l'entrée H,Y,W,j* et d'un budget b, vérifier d'abord F_H(W)_i=Y_i pour i≠j*. Pour chaque T⊆[m]\{j*} de taille ≤b :

- construire les trois matrices de (3), omettre T et j* ;
- calculer leurs bases de noyau par Gauss ;
- énumérer leurs vecteurs, rejeter dès qu'un sommet reçoit plus d'un summand de Sylow non nul, décoder h ;
- vérifier toutes les équations de Y et retourner un vrai témoin dès qu'il existe.

Si aucun candidat ne convient, rejeter **l'existence d'une réparation avec au plus b lignes visibles non commutatives**, et rien de plus. Par le théorème 1, l'algorithme est exact pour cette question, sur tout hôte fini. On peut aussi lister tous les témoins correspondants (dédupliquer les T si besoin). Noter k_p=dim ker L_p(W) avant suppression et C=∏_p p^{d_p}=944784000000. Un majorant uniforme du coût est

    poly(n+m) · (∏_p p^{k_p}) · C
      · ∑_{q=0}^{min(b,m-1)} binom(m-1,q) C^q.            (5)

Le coût inclut Gauss dense et la vérification des candidats. L'énumération peut être effectuée en flux. Sur les bons hôtes du théorème 2, les k_p sont bornés par des constantes indépendantes de W,Y. Pour b fixé, (5) est polynomial. Pour b variable, cela donne un coût n^{O(b+1)} sur ces hôtes, et non une garantie polynomiale générale. Si T est fourni avec |T|=O(log n), il suffit de résoudre une fois les systèmes et le coût reste polynomial sur les bons hôtes. Si b=m-1, la méthode couvre toutes les réparations, mais la borne n'est plus polynomiale. Une coupure de temps sur les hôtes hors garantie doit rendre « indéterminé », pas « impossible ».

Pour b=0, le coût est celui de trois Gauss, puis un nombre borné de candidats sur les hôtes typiques. Le résultat vaut pour tout ancien vécu W, même choisi adversarialement. Ce n'est pas un algorithme d'inversion plantée depuis Y seul : l'ancien vécu est une donnée essentielle.

### 4.2. Filtre de rang sans énumération

**Corollaire.** Fixer T. Si, pour les trois p,

    ker L_p(W)|_{[m]\(T∪{j*})} = ker L_p(W)|_{[m]\T},    (6)

aucune réparation avec T comme ensemble autorisé de lignes visibles non commutatives ne peut modifier le port j*. L'égalité se teste en comparant les rangs, même lorsque la nullité est grande.

Preuve. Toute réparation encodée par le théorème 1 satisfait alors les trois équations linéaires du port j*. Avec la condition de support, le lemme (2) impose que le produit transporté au port soit e. Donc F_H(Z)_j*=F_H(W)_j*, contradiction. ∎

L'échec du test (6) ne garantit pas une réparation : le choix du support dans les noyaux et les produits sur T restent à vérifier. On peut affiner le filtre en essayant les 60² triplets de corrections au port qui donnent le résidu demandé (la troisième est déterminée par les deux autres et W). Pinner leurs encodages dans les trois systèmes et vérifier leur consistance par Gauss est polynomial, mais une extension linéaire peut encore violer le support à d'autres sommets. Ne pas confondre ce filtre avec le solveur complet.

## 5. Deux hôtes concrets et vérification finie

Le script autonome `Kernel-R-increment-10-repair-lifts-check.py` a été exécuté. Il utilise A5 comme permutations p(0),...,p(4) avec composition de droite à gauche, sans dépendance externe. Les vérifications locales sont exhaustives : 216000 triplets ordonnés, exactement 300 satisfont les trois sommes nulles, en accord avec le produit e commutatif ; 10800 tests d'équivariant (3600 paires g,h pour chacun des trois p).

### 5.1. Une vraie réparation d'ordre cinq par Gauss

Sur neuf sommets numérotés 0,...,8, prendre

    (4,5,6), (1,2,6), (1,2,8), (0,1,4),
    (0,3,5), (2,3,7), (0,2,4), (5,7,8),
    (4,5,8), (3,6,8), (1,3,7), (0,6,7).

L'hôte est simple et 4-régulier. W=e^9 ; effacer/modifier le dernier triple. Les nullités des trois relèvements poncturés sont (0,10,6). Après filtrage du support dans chaque module, il reste respectivement (1,21,25) candidats. La combinaison des trois listes donne 45 témoins visibles et 25 valeurs possibles au port : e et les 24 éléments d'ordre cinq. Il existe donc de vraies réparations que l'arrondi limité aux involutions du vécu ancien n'aurait pas couvertes. Dans cet exemple précis, le relèvement F2 poncturé est injectif, donc aucune réparation par seules involutions ne modifie le port.

Recherche indépendante : un ensemble de deux lettres permet de peeler toutes les autres à partir des lignes visibles. Les 3600 choix de ces lettres ont été énumérés, toutes les lignes vérifiées, et l'ensemble des 45 témoins obtenu coïncide exactement avec celui des trois systèmes. Tous ces témoins sont commutatifs sur les lignes visibles. Il s'agit d'une vérification de cet hôte, pas d'un théorème général d'exactitude de la seule classe commutative.

### 5.2. Une vraie réparation impossible à obtenir par la seule commutation

Sur six sommets, prendre les triples ordonnés

    (2,1,4), (2,0,3), (3,2,4), (3,0,5),
    (1,0,2), (1,0,5), (5,4,1), (4,5,3).

W=e^6. Modifier seulement le sixième triple (indice 5, (1,0,5)) en la cible (0,4,3,2,1) en notation de permutations (une involution). Les autres cibles sont e. Un vrai témoin est

    ((0,2,1,4,3), (0,1,3,4,2), (0,2,3,1,4),
     (0,4,2,1,3), (0,2,1,4,3), (0,4,1,3,2)).

Tous les produits ont été vérifiés exactement, ainsi que la simplicité et le degré quatre. À W=e^6, chaque L_p(W) est d_p copies de la matrice d'incidence M sur F_p. Le rang de M est 4 dans chacun des trois corps, et reste 4 après suppression du port. Le filtre (6) exclut donc **toute** réparation commutative, sans énumérer les grands noyaux. Pourtant le témoin ci-dessus existe. Il présente sept lignes visibles non commutatives.

Une énumération indépendante des 3600 choix de deux lettres de peeling a trouvé huit témoins pour cette cible, et le minimum du nombre de lignes visibles non commutatives est exactement sept (toutes les lignes visibles). Ces nombres sont des contrôles finis ; la non-existence d'une réparation commutative découle aussi du calcul de rang et du lemme (2).

Cet exemple est important : même avec l'ancien vécu connu entièrement, un seul résidu involutif au port n'implique pas que la réorganisation puisse se faire par involutions ou, plus généralement, par transports commutatifs. Il n'y a pas de justification pour imposer cette propriété à une solution générale.

## 6. Pont avec les dernières passes et limite exacte

Le relèvement construit l'ancienne diagonale W directement à partir de la donnée du problème : il ne cherche plus la bonne diagonale de l'incrément 05. L'incrément 06 devient un moyen de borner l'ensemble des candidats pour une réorganisation à commutation locale, et les suppressions traitent les exceptions sans supposer la rigidité robuste plantée. La réduction à deux supports de 07–09 garde son rôle d'avertissement : le filtrage par support peut être difficile si les nullités sont grandes.

La question algorithmique initiale reste la réparation exacte universelle de H,Y,W avec une seule ligne modifiée. Pour que la voie ici donne un algorithme général, il faudrait contrôler les noyaux pertinents et les lignes visibles non commutatives, ou disposer d'un autre mécanisme qui calcule ces dernières sans les énumérer. Ni le théorème 2 (hôtes typiques), ni le contre-exemple fini, ni la seule NP-complétude ne démontrent P=NP ou P≠NP. Un algorithme restreint aux hôtes aléatoires ou aux réparations commutatives ne suffit pas pour la réduction sur hôtes construits proposée par Nicolas. Je n'ai pas réarbitré son gadget à une seule ligne.

Aucun nouveau commit ni compilation Lean. Les preuves d'exactitude et de nullité sont sur papier. Le script joint a réellement été exécuté ; les sorties du §5 proviennent de cette exécution. Aucune nouvelle recherche bibliographique.
