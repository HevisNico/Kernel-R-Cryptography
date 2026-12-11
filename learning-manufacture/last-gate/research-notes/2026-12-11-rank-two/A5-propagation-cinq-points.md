# Kernel R — Propagation de permutations à partir d'une image sur cinq

Note sur papier, 11 décembre 2026. **Résultat algorithmique, pas une borne inférieure de circuits.** On inverse le sens de l'attaque pour examiner la structure de l'inverseur de l'hôte A5. Le calcul fini est reproductible par `A5-point-propagation-check.py`, exécuté avec des fractions exactes et des arrondis supérieurs rationnels. Aucun résultat de nouveauté bibliographique n'est revendiqué.

## 1. Énoncé

Soit G=A5, vu comme le groupe des permutations paires de cinq points. H est un hôte simple, ordonné, 3-uniforme 4-régulier. On utilise deux propriétés déjà visées dans HOST-MAP.md du dépôt (section 1.7 et propriété locale des hôtes aléatoires) :

1. Toutes sauf o(n) variables possèdent un voisinage d'incidence arborescent jusqu'à distance 8 (quatre étages de contraintes).
2. Il n'existe aucun stopping set non vide de taille <=0.45n. Un stopping set est un ensemble de variables qu'aucune contrainte ne rencontre exactement une fois.

Fixer **n'importe quel** témoin z, et y=F_H(z). Indépendamment pour chaque variable v, effacer son observation avec probabilité 1/100 ; sinon choisir P_v uniforme dans {1,...,5} et fournir S_v=z_v(P_v). Les effacements et les points sont indépendants du témoin. Une observation présente laisse exactement 12 candidats au lieu de 60. L'algorithme ci-dessous ne reçoit aucune autre information cachée.

**Théorème.** Pour chaque z fixé, quatre tours de messages de faisabilité locale puis un peeling reconstruisent z avec probabilité >=1-exp(-c n) sur ces observations, pour n assez grand et c>0 indépendant de z et n. Les opérations sur les alphabets constants coûtent O(n) au modèle RAM avec listes d'adjacence et file de peeling. L'algorithme se simule donc par un circuit de taille polynomiale (on ne revendique pas un circuit de taille linéaire pour le peeling).

La conclusion ne suppose pas Proposition P, ni quasi-unicité. Elle peut reconstruire un témoin particulier même lorsque le mot public admet plusieurs témoins, grâce aux observations.

## 2. Algorithme : domaines et messages

D_v={g∈A5:g(P_v)=S_v} si la lecture est présente, D_v=A5 sinon. Initialiser le message d'une variable vers une de ses contraintes à D_v. Un message de contrainte vers variable conserve exactement les valeurs pour lesquelles il existe deux valeurs des messages des deux autres variables satisfaisant le produit public. Un nouveau message variable vers contrainte est l'intersection du domaine initial et des trois messages des autres contraintes. Pour une variable racine, intersecter son domaine initial avec les quatre messages des contraintes. Un tour signifie un passage des contraintes puis des variables. Le domaine racine après r tours utilise les messages variable-vers-contrainte après r-1 tours.

Tous les domaines et messages contiennent la lettre vraie, par induction. Après quatre tours, fixer les lettres dont le domaine est un singleton. Tant qu'une contrainte ne contient qu'une inconnue, la déterminer par latinité. Si le résidu est <=0.45n, l'hypothèse 2 force la terminaison.

## 3. Recentrage exact sur la lettre vraie

Pour l'analyse (pas pour le calcul), écrire tout candidat z'_v=z_v h_v. La lecture présente impose h_v(P_v)=P_v. Dans la contrainte (a,b,c), l'équation z'_a z'_b z'_c=z_a z_b z_c devient

    ((z_b z_c)^(-1) h_a (z_b z_c)) (z_c^(-1) h_b z_c) h_c = 1.

Les trois inconnues résiduelles sont donc conjuguées par des constantes dépendant de z. On fixe z tout au long de la preuve. La conjugaison préserve le nombre de points déplacés. Sur une boule arborescente, les messages entrants proviennent de sous-arbres disjoints et dépendent de tirages de points et d'effacements indépendants. Cette indépendance est conditionnelle à z fixé : aucune hypothèse de témoin aléatoire n'est utilisée.

Pour g∈A5, notons t(g) le nombre de points déplacés. Les types t=0,3,4,5 ont respectivement 1,20,15,24 éléments. Pour un élément de type t, la probabilité d'être admis par le domaine initial vaut

    p_t = eps + (1-eps)(5-t)/5, eps=1/100.

Cette formule est uniforme pour tous les choix de z.

## 4. Premier passage : calcul sans approximation

Pour un point x, écrire A_x=Stab_G(x). Si x=y, A_x A_y=A_x. Si x≠y, A_x A_y est exactement l'ensemble des g tels que g(y)≠x : A_y fixe y et A_x agit transitivement sur les quatre points autres que x. Réciproquement, si g(y)≠x, choisir a∈A_x tel que a(y)=g(y), puis a^{-1}g∈A_y.

Pour un élément fixé h qui déplace t points, il existe exactement 2t paires (x,y) de points pour lesquelles h n'appartient pas à A_x A_y : t paires égales sur un point déplacé et t paires distinctes x=h(y) sur un point déplacé. Le résultat est identique pour h^{-1}. Si l'une des deux lectures est effacée, un domaine est G et le produit est G. Le premier message de contrainte admet donc h avec probabilité

    q_0(t)=1-(1-eps)^2*2t/25.

En particulier un message variable-vers-contrainte après le premier tour admet h avec probabilité au plus

    a_1(t)=p_t q_0(t)^3.

Les trois facteurs sont indépendants sur l'arbre conditionnellement à z ; les conjugaisons ne modifient pas le type de h.

## 5. Récurrence des tours suivants

Si a_l(t) majore uniformément la probabilité qu'un élément de type t survive dans un message variable-vers-contrainte, poser

    q_l(t(h)) = min(1, sum_{g∈G} a_l(t(g)) a_l(t(g^{-1}h^{-1}))).
    a_{l+1}(t)=p_t q_l(t)^3.

Preuve : mettre par permutation cyclique la variable de destination en tête du produit égal à 1. Pour une valeur g du premier enfant, la valeur du second est forcée ; faire l'union sur les 60 valeurs de g. Les deux messages des enfants sont indépendants, et leur conjugaison préserve les types. La racine a quatre contraintes au lieu de trois. Par linéarité de l'espérance, le nombre moyen de mauvaises lettres encore présentes à la racine après l+1 tours est au plus

    R_{l+1}= sum_{t!=0} N_t p_t q_l(t)^4,

avec N_3=20,N_4=15,N_5=24. En particulier la probabilité d'un domaine non singleton est <=R_{l+1}. Le calcul utilise une union pour chaque message de contrainte, pas une hypothèse d'indépendance entre les valeurs candidates d'un message.

Voici les matrices de convolution C_t(u,v)=#{g:t(g)=u,t(g^{-1}h^{-1})=v} pour un h de type t, dans l'ordre (0,3,4,5) :

    C_3 = [[0,1,0,0],[1,7,6,6],[0,6,3,6],[0,6,6,12]]
    C_4 = [[0,0,1,0],[0,8,4,8],[1,4,2,8],[0,8,8,8]]
    C_5 = [[0,0,0,1],[0,5,5,10],[0,5,5,5],[1,10,5,8]]

Elles sont indépendantes du choix de h de même type : ceci se vérifie aussi par conjugaison dans S5, qui préserve A5. Chaque matrice somme à 60.

Avec eps=0.01, voici les majorants calculés en arrondissant chaque valeur de la récurrence vers le haut à 10^(-9) :

| Messages après l tours | a_l(3) | a_l(4) | a_l(5) | Borne R_{l+1} |
|---|---:|---:|---:|---:|
| 1 | .181605412 | .067256524 | .002247114 | 2.943685835 |
| 2 | .178918724 | .028263079 | .000339710 | 1.463289857 |
| 3 | .109373061 | .009368773 | .000101639 | .080857544 |
| 4 | .012712615 | .000387094 | .000003570 | .000004076 |

Les majorants R>1 sont inutiles comme probabilités mais légitimes comme espérances de cardinal. Le programme vérifie les matrices pour chacun des 60 éléments et q_0 sans effacement par énumération, puis certifie R_4<81/1000 avec des rationnels. Donc après quatre tours une racine dont le voisinage est arborescent est déterminée avec probabilité >0.919.

## 6. Concentration et peeling

Pour z fixé, soit U le nombre de variables non déterminées après quatre tours. Même sur les boules non arborescentes la procédure est sûre, mais on leur attribue une probabilité d'échec de 1. On a donc E U <=.081n+o(n). Modifier un tirage (effacement,point) affecte seulement les racines à distance primale au plus quatre, car leur domaine est une fonction locale à quatre étages. Le degré primal est au plus huit. Le nombre de racines affectées est donc <=D=1+8+8²+8³+8⁴, constante. Les n tirages sont indépendants. Par différences bornées,

    Pr[U>0.45n] <= exp(-2(0.45n-E U)^2/(n D²)) <= exp(-c n).

Par exemple E U<=0.1n pour n assez grand, donnant c=2*.35²/D². Cette borne est uniforme en z fixé. Les domaines singleton sont toujours exacts ; le résidu de peeling est un stopping set inclus dans les <=0.45n inconnues. L'hypothèse 2 exclut un résidu non vide. Cela démontre le théorème.

## 7. Conséquence algorithmique : énumération sur cinq valeurs au lieu de 60

On ne reçoit plus aucune observation S_v ; on choisit le masque et les points soi-même. Pour chaque possibilité des réponses à ces lectures (cinq valeurs par lecture), on lance l'algorithme et vérifie le témoin proposé. Une bonne branche, celle des réponses vraies, réussit avec probabilité 1-exp(-c n) pour tout témoin fixé. Par Chernoff, le nombre de lectures est <=.995n sauf avec probabilité exp(-c' n). Écarter les masques trop grands.

Pour chaque H satisfaisant les deux hypothèses, on peut fixer L masques indépendants (points compris), où L est une constante assez grande pour que L min(c,c')>ln 60 après absorption des facteurs constants. L'union sur les 60^n témoins garantit l'existence d'une telle collection pour laquelle **chaque témoin** est reconstruit dans au moins une branche. C'est une fixation non uniforme ; elle ne fournit pas un algorithme polynomial pour trouver la collection. La version randomisée est uniforme à partir de H.

Coût : O(poly(n) * 5^(.995n)) pour la version non uniforme, avec vérification exacte sur tous les mots publics. Sur un mot impossible, aucun témoin n'est accepté. En collectant toutes les affectations vérifiées, on peut même énumérer la fibre. La borne améliore le coût de l'énumération de lettres entières de la section 1.8 de HOST-MAP sur ces hôtes, mais reste exponentielle. Aucun gain polynomial ni séparation de classes n'est impliqué.

## 8. Lien avec l'attaque sur A5 et statut

Le groupe A5 n'est pas seulement un groupe parfait. Il agit sur cinq points ; un stabilisateur de point est A4, et l'intersection de deux stabilisateurs distincts a ordre 3. Les contraintes entre ces sous-groupes rendent la partie restante du calcul rapidement soluble dès que les images de points appropriées sont connues. Le résultat est une attaque constructive sur le véritable inverseur, utilisant la latinité, le voisinage arborescent et le seuil de stopping sets. La recherche d'images de points depuis Y seul reste non résolue. Sans aucune lecture initiale, les messages valent G et restent G indéfiniment.

Ce résultat ne constitue pas une preuve que les images de points sont difficiles, et ne suffit pas à démontrer NP ⊄ P/poly. Il ne faut pas transformer le nombre de branches de cette énumération en borne inférieure pour des circuits arbitraires. Il peut aider à examiner les vraies possibilités de décodage au lieu de supposer d'emblée qu'elles sont impossibles.

Aucune littérature supplémentaire consultée ; hypothèses d'hôte reprises de la section 1.7 et des résultats sur les boules de `HOST-MAP.md`, et de la PR #56 pour le cadre de plantation. Aucun dépôt modifié ni recompilation Lean. Calcul fini exécuté en Python ; preuve sur papier à arbitrer.
