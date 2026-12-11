# Kernel-R — incrément 03 : la question de descente constructive

11 décembre 2026 — clarification de la cible, et pont déterministe avec l'incrément 02. Aucun résultat de séparation ni d'égalité de P et NP n'est revendiqué.

## 1. Entrée et promesse

K = F₄, L = F₁₆, G = SL₂(K). Une instance est (H,Y,X₀), où H est un hôte simple à triples ordonnés de variables distinctes, Y un mot de G^m, et X₀ une matrice symétrique normalisée (X₀₀ = 1) de rang exactement deux qui satisfait les quinze identités quadratiques locales de l'incrément 02. Ces propriétés de X₀ se vérifient en temps polynomial. Elles ne constituent pas une preuve de l'existence d'un témoin de base.

On note L⁺(H,Y) l'espace affine des matrices satisfaisant ces identités, et F_H(z)_j = z_a z_b z_c. Les témoins de base sont les z ∈ G^n tels que F_H(z)=Y. La question est uniforme : H fait partie de l'entrée ; un même algorithme doit fonctionner sur toute la famille annoncée, avec un exposant de temps fixé indépendamment de l'instance.

La réduction SAT vers cette famille, avec X₀ de rang deux fourni même dans le cas NO, est celle annoncée par Nicolas dans son message de 14:04. Elle reste à arbitrer intégralement (y compris les gadgets et la régularisation). Les implications vers P=NP ci-dessous sont conditionnelles à cette réduction.

## 2. Porte constructive

Pour X de rang deux normalisé, l'incrément 02 donne la décomposition X=aaᵀ+bbᵀ et les listes D_v(X) = {A_v + λ B_v : λ ∈ K} ∩ G, A_v et B_v désignant les blocs matriciels de a et b.

Notons X *utile* si X ∈ L⁺(H,Y), X₀₀=1, son rang est un ou deux, et il permet de récupérer un témoin :
- rang un : sa première colonne fournit le témoin ;
- rang deux : le produit des listes contient au moins un témoin de F_H(z)=Y.

Sous le théorème local d'affinité de l'incrément 02 (preuve sur papier et vérification finie), l'utilité se décide en temps polynomial, par construction des relations et élimination de Gauss. Un témoin est produit en cas de réussite. L'échec pour une matrice donnée ne signifie pas que Y est impossible.

**Question D.** Existe-t-il un algorithme déterministe uniforme, de temps polynomial sur toutes les entrées promises (H,Y,X₀), qui renvoie une matrice utile dès qu'un témoin de base existe ? Il peut échouer ou renvoyer une matrice non utile sur les instances NO. On vérifie systématiquement sa sortie.

Si D est résolue positivement, tester la sortie par l'algorithme précédent décide exactement l'appartenance de Y à Im F_H. Si la réduction de la section 1 est valide, cela donne P=NP. Inversement, P=NP permet de décider et de reconstruire un témoin par autoréduction, puis de renvoyer sa matrice de rang un. Donc D est équivalente à P=NP sur cette famille, sous ces hypothèses. Cette équivalence n'est pas une avancée de complexité par elle-même.

## 3. Fait élémentaire : le rang deux utile existe dans chaque instance YES

Même si l'on impose un rang exactement deux à la sortie, l'existence ne constitue pas un obstacle supplémentaire.

Soit z un témoin, a=(1,vec(z)). Choisir un vecteur b non nul, b₀=0, porté par une seule entrée matricielle d'une seule variable. Poser X=aaᵀ+bbᵀ. Les vecteurs a,b sont indépendants, et X a rang deux. Sa normalisation est conservée. Le bloc non nul de b est de rang un, donc son déterminant est nul. Dans chaque relation quadratique locale, les contributions quadratiques de b sont nulles : les termes bilinéaires entre deux blocs distincts sont nuls, et les termes de déterminant sont nuls. Les termes linéaires sont ceux de a. Ainsi X ∈ L⁺(H,Y). Toutes ses listes contiennent le témoin z, avec λ=0 partout.

Réciproquement, une matrice utile contient par définition un témoin. Donc « existe-t-il une matrice utile ? » est exactement la question de faisabilité initiale, même en rang exactement deux. Il faut exploiter X₀ fourni, et non invoquer seulement l'existence de X.

Cette construction ne prétend pas produire X à partir de X₀ sans connaître z.

## 4. Le bit et le vécu : une cible plus économique en sortie

Sur les hôtes construits de HOST-MAP §1.12, la complétion d'un port peut indiquer la valeur forcée d'un bit. L'autoréduction `SelfReduction.lean` permet de choisir successivement les bits d'un témoin SAT : lorsque seule une branche possède une extension, il faut choisir cette branche ; lorsque les deux en possèdent, n'importe laquelle convient ; lorsque aucune n'en possède, la vérification finale rejette. Un oracle exact sur les complétions uniques suffit donc (avec le bon encodage du bit, une construction uniforme et une borne polynomiale commune).

Cela donne une variante de D : produire le bit forcé en temps polynomial à partir des instances de port, sans nécessairement produire une matrice utile pour toutes les instances satisfaisables. Il faut toutefois pouvoir obtenir les données auxiliaires promises sur ces instances de l'autoréduction. Le fait, annoncé par Nicolas, que les 60 valeurs candidates possèdent des matrices de rang deux montre que la seule faisabilité de rang deux ne fournit pas cet oracle.

Il ne faut pas confondre complétion unique d'une lettre et unicité de l'ensemble du témoin.

## 5. Deux régimes distincts

- Sur les hôtes construits NP-complets : D, ou un oracle uniforme de bit forcé avec les données auxiliaires requises, pourrait donner P=NP. Une réponse négative générale à D, sous les équivalences et la réduction annoncées, donnerait P≠NP.
- Sur les hôtes aléatoires plantés : produire un témoin approché dans la fenêtre de rigidité robuste déclenche la réparation ; mais une réussite polynomialement calculable sur cette seule distribution ne donne pas P=NP. Une preuve excluant tout inverseur polynomial sur cette distribution suffirait à P≠NP, avec les quantificateurs appropriés.

## 6. Bilan et statut

Les incréments 01 et 02 apportent des tests extensionnels, des conditions de descente et un arrondi affine. La question D isole la sélection d'une matrice utile à partir d'une matrice déjà faisable, ou, sur les ports, la sélection de la valeur forcée. La connexité ou l'existence d'une suite de transformations ne suffit pas : il faut une procédure uniforme de temps polynomial, ou une obstruction démontrée pour toute telle procédure.

La construction de la section 3 est une preuve élémentaire sur papier, sous l'hypothèse de triples à variables distinctes. Pas de nouveau calcul fini, de compilation Lean ni de modification de GitHub. Les résultats des incréments précédents ne sont pas déclarés nouvellement arbitrés. La réduction de rang deux fournie par Nicolas n'a pas été vérifiée intégralement dans cette passe.
