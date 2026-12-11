# Kernel R — L'image de l'hôte comme faisabilité de rang un sur F₄

Note de recherche, 11 décembre 2026. **Aucune séparation de P et NP n'est démontrée.** La note propose une formulation matricielle exacte et une limite certifiée de sa relaxation locale. Elle ne postule pas la difficulté des hôtes aléatoires.

## 1. Représentation du groupe

Soit K=F₄=F₂[ω]/(ω²+ω+1). Le groupe SL₂(K) a (4²−1)·4=60 éléments : pour chacune des 15 premières colonnes non nulles, il existe exactement 4 secondes colonnes qui donnent un déterminant égal à 1. Il agit fidèlement sur la droite projective à cinq points : le noyau de l'action projective est scalaire, et un scalaire de déterminant 1 vérifie λ²=1, donc λ=1 en caractéristique 2. Son image dans S₅ a indice 2 et est A₅ (l'unique sous-groupe d'indice 2, par les transpositions conjuguées qui engendrent S₅). Les deux alphabets se recodent par une table fixe.

Chaque lettre cachée est ainsi une matrice M_v de quatre scalaires. La contrainte pour un triple ordonné (a,b,c) est M_a M_b M_c=Y_j, où Y_j∈SL₂(K) est public. En imposant det(M_v)=1 pour tout v, elle équivaut exactement à

    M_a M_b = Y_j adj(M_c).

L'adjointe est linéaire en les quatre coefficients en dimension 2. On obtient donc un système quadratique sur 4n inconnues, avec n+4m équations scalaires. Aucune approximation ici.

## 2. Relèvement matriciel exact

Indexons un vecteur x de longueur 4n+1 par 0 et les quatre coefficients de chaque M_v, avec x₀=1. Introduisons une matrice symétrique X de taille (4n+1)×(4n+1). Remplaçons toute constante 1 par X₀₀=1, toute inconnue x_i par X₀ᵢ, et tout produit x_ix_j par Xᵢⱼ dans les équations quadratiques. Cela définit un sous-espace affine L_H(Y) sur K.

**Théorème.** Y∈Im(F_H) si et seulement si L_H(Y) contient une matrice de rang 1.

Sens direct : X=xxᵀ. Sens inverse : X₀₀=1 et rang X=1 donnent Xᵢⱼ=Xᵢ₀X₀ⱼ par les mineurs 2×2. Avec x_i=X₀ᵢ, on a X=xxᵀ et les équations quadratiques originales. Les déterminants garantissent que toutes les lettres sont dans SL₂(K), donc dans A₅ après recodage. La construction est uniforme, de taille polynomiale, avec seulement O(n+m) égalités linéaires avant éventuels renforcements.

## 3. Toutes les conséquences quadratiques d'une contrainte

Pour Y=I, les solutions sont (A,B,C) avec A,B∈SL₂(K) et C=adj(AB). Il y en a 3 600. L'espace des polynômes formels de degré total ≤2 sur les 12 coefficients a dimension 1+12+78=91. La matrice d'évaluation de ces 91 monômes sur les 3 600 solutions a rang 76 sur K (élimination de Gauss exacte, programme joint). Le noyau a donc dimension 15.

Les quinze équations suivantes sont linéairement indépendantes dans cet espace : trois déterminants moins 1, et les douze coordonnées des trois identités matricielles

    AB=adj(C), BC=adj(A), CA=adj(B).

Pour le voir, les termes quadratiques des déterminants vivent à l'intérieur de blocs distincts, et les quatre coordonnées de chaque produit de deux matrices contiennent des monômes distincts qui n'appartiennent à aucune autre coordonnée; les trois produits concernent trois paires distinctes de blocs. Les quinze équations engendrent donc **toutes les identités polynomiales locales de degré ≤2** (sur K, y compris les termes constants) du triple. Pour Y arbitraire, le changement linéaire inversible C'=CY⁻¹ ramène ABC=Y à ABC'=I. Les identités transformées sont les trois déterminants et les douze coordonnées de

    AB=Y adj(C), BC=adj(A) Y, CY⁻¹ A=adj(B).

Cette conclusion utilise la vérification finie du rang; ce rang a été calculé, non postulé. Elle concerne les conséquences d'un seul triple, pas celles combinant plusieurs triples.

## 4. Contre-test : rang borné pour toute instance, même impossible

Renforçons L_H(Y) par toutes les identités locales de degré ≤2 de chaque triple, linéarisées comme au §2. Appelons le nouvel espace L⁺_H(Y). Le critère de rang un reste exact, car toutes ces identités sont nécessaires, et les contraintes initiales sont conservées.

Soit Γ le graphe simple des variables où deux variables sont adjacentes si elles apparaissent dans une même contrainte. Si l'hôte est simple et 4-régulier, Γ a degré maximal 8, donc une coloration gloutonne avec au plus 9 couleurs. Soit e₀ le vecteur unité de la coordonnée 0. Pour chaque couleur t, soit v_t le vecteur dont le bloc à la variable v vaut (1,0,0,1) lorsque v est de couleur t, et zéro sinon, et dont la coordonnée 0 est nulle. Posons

    X = e₀ e₀ᵀ + Σ_t v_t v_tᵀ.

Alors X₀₀=1 et X₀ᵢ=0 pour i≠0. Les moments quadratiques internes à chaque bloc de quatre coordonnées sont ceux de la matrice I, donc le déterminant linéarisé vaut 1. Pour toute paire de variables d'une contrainte, les couleurs diffèrent, donc tous les moments quadratiques croisés sont nuls. Les trois produits matriciels bilinéaires linéarisés sont ainsi nuls, comme tous leurs membres droits linéaires. Toutes les identités locales de degré ≤2 sont satisfaites, grâce au §3.

Enfin rang(X)≤1+9=10. **Pour chaque Y∈SL₂(K)^m, même hors de l'image, L⁺_H(Y) contient une matrice explicitement calculable de rang ≤10.** En ne conservant que la contrainte AB=Y adj(C) par ligne et les déterminants, il suffit de colorier le graphe des paires (a,b) de degré ≤4 : la même construction donne rang ≤6.

La faisabilité linéaire et même la simple existence d'un rang borné ne décident donc pas l'image. Ceci ne réfute pas un algorithme polynomial de rang un, ne donne pas une borne pour toutes les méthodes de rang, et n'établit rien sur la difficulté moyenne.

## 5. Conséquence uniforme, conditionnée par la réduction du dépôt

Le §1.12 de HOST-MAP (branche PR #56, commit 2051f2c6f07222ee51dbccf230c157b6daad3d4d) donne une construction explicite de gadgets A₅ et une famille H*_N 3-uniforme 4-régulière conçue pour la lecture d'un bit effacé. La réduction gloutonne à une complétion unique est une réduction uniforme en temps polynomial dès lors que la famille est générée en temps polynomial par les gadgets décrits. Un décideur exact de l'image permet de lire la complétion par 60 appels; hors promesse la réduction gloutonne vérifie la satisfaction finale. En utilisant ce résultat du dépôt, un algorithme uniforme polynomial décidant l'existence d'un rang un dans les espaces L⁺_H(Y) pour tous ces hôtes entraîne P=NP. Réciproquement, le problème de rang un est dans NP (certificat x ou X), donc P=NP entraîne un tel algorithme.

On obtient donc, sous cette réduction uniforme explicite, une équivalence avec P=NP pour ce problème **structuré**, avec une solution de rang ≤10 connue dans tous les cas. Cela n'implique pas que le problème soit difficile sur les hôtes aléatoires, ni que le rang minimal ne soit pas calculable en temps polynomial. Le nouvel objet à étudier est la compatibilité simultanée des équations locales sous l'exigence de rang un, et non le rang des matrices de communication.

Source interne : https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/2051f2c6f07222ee51dbccf230c157b6daad3d4d/learning-manufacture/last-gate/HOST-MAP.md (section 1.12).

## Statut

Les §§1–4 sont des arguments sur papier, avec calcul exact au §3 fourni en Python/NumPy. Le §5 utilise la réduction déjà écrite dans le dépôt, sans nouvelle vérification intégrale du gadget ou de sa régularisation. Aucun commit ni compilation Lean. Pas de preuve de P≠NP, ni de P=NP, ni de NP⊄P/poly.
