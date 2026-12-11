# Kernel-R — Tentative constructive d'inversion approchée : propagation et contraction

11 décembre 2026. **Résultat sur un algorithme précis, pas une borne pour P.** On teste la propagation de croyances (sum-product) comme mécanisme pour produire une première affectation approchée depuis le mot public, et l'on démontre un bassin de contraction uniforme, même avec des graines arbitrairement fortes sur un petit ensemble de variables. L'argument est déterministe, y compris pour un mot public impossible. Il vaut pour tout groupe fini. Il n'établit ni P=NP ni P≠NP.

## 1. Algorithme testé

Soit H un hôte 3-uniforme 4-régulier et G=A5 (q=|G|=60). Chaque contrainte est un triple ordonné (a,b,c) et impose z_a z_b z_c=y_e. Pour toute arête d'incidence, notons f_{v→e} une densité non négative sur G, de moyenne 1 pour la mesure uniforme. Le message de contrainte vers a est

    g_{e→a}(x) = E_h[f_{b→e}(h) f_{c→e}(h^{-1} x^{-1} y_e)].

Il a automatiquement moyenne 1 puisque x↦h^{-1}x^{-1}y_e est bijectif. De même aux deux autres positions : pour une valeur fixée de la destination, les deux lettres restantes sont reliées par une bijection ; fixer l'une des deux et laisser varier la destination fait parcourir G à l'autre.

En dehors des sommets munis d'un a priori particulier, le nouveau message f_{v→e} est le produit des trois messages entrants g_{e'→v}, e'≠e, normalisé par sa moyenne. La croyance finale d'un sommet est le produit normalisé des quatre messages entrants. Un tour synchrone calcule toutes les contraintes puis toutes les variables. Les messages des sommets fortement informés peuvent être choisis arbitrairement, même en fonction de tous les Y et des messages précédents : il suffit qu'ils restent des densités normalisées. Ceci évite toute hypothèse sur une normalisation éventuellement nulle à ces sommets pour des données incohérentes.

## 2. Deux inégalités exactes à la contrainte

Écrivons f_b=1+u, f_c=1+v. Les deux termes linéaires dans la moyenne disparaissent, par bijectivité et moyenne nulle. Il vient

    ||g-1||∞ ≤ ||u||∞ ||v||∞.

D'autre part, même lorsque l'une des densités est arbitraire, la positivité et la normalisation donnent

    ||g-1||∞ ≤ min(||u||∞, ||v||∞).

Par exemple g(x)-1=E_h f_b(h)(f_c(T_x(h))-1). Cette moyenne pondérée est en valeur absolue ≤||v||∞. La symétrie par le changement de variable bijectif donne l'autre borne.

En particulier un facteur ayant au moins un message entrant uniforme envoie un message uniforme, quel que soit l'autre message et la valeur publique. Ceci est la latinité du produit ; la perfectivité n'intervient pas.

## 3. Fermeture géométrique des graines fortes

Hypothèse d'hôte (X) : |V(J)|≥7|J|/4 pour chaque ensemble non vide J de contraintes de taille au plus k. C'est l'hypothèse utilisée dans la note précédente `A5-localisation-reutilisations.md`, §2 ; elle est isolée ici comme hypothèse déterministe.

Partir d'un ensemble S de s sommets où les messages sont arbitraires. Supposer 4s+2≤k. Construire K à partir de S par deux opérations, tant que possible :

- si une contrainte rencontre K en deux sommets, ajouter le troisième ;
- si deux contraintes rencontrent chacune K en un sommet et partagent un sommet hors K, ajouter tous leurs sommets.

À chaque opération, inscrire les contraintes employées dans J. Elles sont ensuite entièrement dans K et ne peuvent être comptées de nouveau. On a |K|≤s+3|J|/2 et V(J)⊆K. Le premier dépassement éventuel de |J|>4s donnerait |J|≤4s+2≤k, donc 7|J|/4≤s+3|J|/2, contradiction. Ainsi |J|≤4s et |K|≤7s.

À la fin, une contrainte rencontre K en 0, 1 ou 3 sommets. Tout sommet hors K appartient à au plus une contrainte rencontrant K. Ces deux propriétés suffisent à la preuve suivante ; aucun résultat sur les cycles de Berge ni sur les mots libres n'est utilisé.

Nous autorisons désormais des messages arbitraires à tous les sommets de K, même si les graines véritables étaient seulement dans S. Les variables hors K ont a priori uniforme et utilisent les mises à jour du §1.

## 4. Théorème : contraction en deux tours

Noter δ_t le maximum de ||f_{v→e}^{(t)}−1||∞ sur les messages sortant de v∉K au temps t. Si cet ensemble est vide, le résultat est sans objet ; on peut poser δ_t=0. Supposer δ_0≤1/128. Alors, pour tout l≥0,

    δ_{2l+1} ≤ 3 δ_{2l},
    δ_{2l+2} ≤ 63 δ_{2l}²,
    δ_{2l} ≤ (63 δ_0)^(2^l)/63.

La borne est indépendante de n, y, de la durée du calcul et du comportement des messages dans K.

**Preuve.** Considérer un temps pair et écrire δ=δ_t≤1/128. Les contraintes ne rencontrant pas K ont tous leurs messages entrants extérieurs : par §2, leurs messages sortants ont un écart ≤δ². Une contrainte de bord, rencontrant K une fois, a un autre message extérieur lorsqu'elle envoie vers l'extérieur : son écart est ≤δ, même si le message provenant de K est arbitraire.

Pour des densités entrantes 1−η_i≤g_i≤1+η_i, le produit normalisé a écart uniforme au plus

    ∏_i (1+η_i)/(1−η_i) − 1.

Ceci découle du même encadrement du produit et de sa moyenne ; toutes les densités utilisées hors K sont strictement positives.

Chaque sommet extérieur a au plus un facteur de bord. Au premier tour, le produit de trois facteurs a donc un écart au plus

    ((1+δ)/(1−δ)) ((1+δ²)/(1−δ²))² − 1 ≤ 3δ.

La dernière inégalité suit de l'identité du numérateur 2δ+4δ²+2δ^5 et du minorant du dénominateur pour δ≤1/128. Un message extérieur sortant *vers son facteur de bord* exclut ce facteur du produit. Il est donc encore mieux borné par

    ((1+δ²)/(1−δ²))³ − 1 ≤ 7δ².

Au second tour, les facteurs intérieurs transmettent des écarts ≤(3δ)². Les facteurs de bord vers l'extérieur reçoivent un autre message extérieur orienté vers ce facteur, d'écart ≤7δ². Leurs propres messages sortants vers l'extérieur sont donc d'écart ≤7δ², indépendamment de la contribution venant de K. Tous les facteurs reçus à l'extérieur ont finalement un écart ≤9δ². Le produit normalisé de trois facteurs donne

    δ_{t+2} ≤ ((1+9δ²)/(1−9δ²))³ − 1 ≤ 63δ².

Pour justifier les constantes, pour 0≤η≤9/128²,

    (((1+η)/(1−η))³−1)/η = (6+2η²)/(1−η)³ < 7

(la formule s'étend en η=0 par continuité). De même le coefficient de la première borne est (2+4δ+2δ⁴)/((1−δ)(1−δ²)²)<3. Ces inégalités ont été vérifiées par fractions exactes aux extrémités, tous les majorants étant croissants. Puis 63δ≤63/128<1/2, ce qui conserve la condition sur δ et permet l'induction. La dernière formule est l'itération de 63δ_{t+2}≤(63δ_t)². ∎

En particulier, avec δ_0=0, tous les messages extérieurs restent exactement uniformes, même si les graines sont parfaitement correctes et même si les messages intérieurs disposent d'un oracle global. Avec S=∅, l'initialisation uniforme est un point fixe pour tout mot public ; les petites perturbations retournent vers ce point fixe. Le résultat ne signifie pas que les points fixes non uniformes n'existent pas : un témoin exact fournit notamment des messages ponctuels cohérents sur un mot honnête.

## 5. Conséquence pour un décodeur échantillonnant ses croyances

La croyance normalisée d'un sommet extérieur est le produit de quatre facteurs. Au temps où les messages sortants extérieurs ont écart maximal δ_t, tous les facteurs entrants hors K sont d'écart ≤δ_t (car δ_t≤3/128<1). Donc la croyance a écart ≤10δ_t, puisque

    (((1+η)/(1−η))⁴−1)/η = (8+8η²)/(1−η)⁴ < 10

pour 0≤η≤3/128. Par conséquent, toute valeur de G reçoit probabilité au plus (1+10δ_t)/q ≤(1+30/128)/60<0.021. Le choix du nombre de tours peut être arbitraire. Dans l'algorithme qui échantillonne indépendamment ses lettres depuis ces croyances, conditionnellement à tout ce qui a produit celles-ci, le nombre de lettres correctes hors K est donc dominé par une binomiale de paramètres n−|K| et 0.021. On accorde même au décodeur toutes les lettres correctes dans K. Si s=o(n), |K|=o(n), et la probabilité de reconstruire au moins 0.55n lettres est exp(−Ω(n)) par Chernoff. Ceci vaut pour chaque témoin fixé, et pour tout mot public honnête associé. La réparation de la note sur la rigidité robuste nécessite une approximation bien meilleure encore.

Attention : cette conséquence concerne l'échantillonnage indépendant des croyances, ou l'absence exacte de signal dans les messages uniformes. La contraction en norme infinie ne permet pas de borner les décodeurs qui exploitent les signes de perturbations arbitrairement petites avec une précision illimitée, ou qui utilisent Y séparément pour choisir leurs lettres. Elle ne s'applique pas non plus aux initialisations globales fortement non uniformes, aux mises à jour arbitraires, ou aux algorithmes qui produisent de nouveaux a priori depuis tout Y. Aucun résultat de complexité générale n'en découle.

## 6. Statut pour P versus NP

Le problème précis demeure : pour tout hôte d'une famille pertinente et tout mot honnête, trouver en temps polynomial un témoin, ou, sur une famille satisfaisant le lemme de rigidité robuste, trouver une affectation assez proche pour la réparation. La rigidité robuste ne garantit cette réparation que pour les témoins non exceptionnels et dans sa fenêtre de validité. Pour réfuter P=NP il suffirait d'exclure tous les algorithmes uniformes polynomiaux, même sur la loi plantée de bons hôtes ; il ne suffit pas d'exclure la propagation ci-dessus. Pour établir P=NP, il faudrait résoudre toutes les instances du problème NP-complet de membership (ou produire un témoin en temps polynomial pour tous les mots satisfaisables de cette classe), pas seulement les hôtes aléatoires.

Cette passe teste un algorithme précis et indique une raison structurelle pour laquelle une initialisation locale faible ne fournit pas les premières lettres fiables. La géométrie contrôle les graines fortes, mais le mécanisme de contraction vaut aussi pour les groupes résolubles et abéliens, qui admettent des algorithmes globaux efficaces dans les cas du dépôt. Il n'est donc pas une séparation propre à A5. Un calcul global exploitant la structure spécifique des équations est toujours à trouver, ou à exclure. Aucune modification du dépôt, aucune compilation Lean. Les seules vérifications exécutées sont les bornes arithmétiques rationnelles ; la preuve générale est sur papier.

Sources de contexte : `A5-propagation-cinq-points.md` (propagation après observation d'une image), `A5-localisation-reutilisations.md` §2 (clôture), HOST-MAP.md §§1.12–1.13, 3.7–3.8, PR #56 : https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/56 . Pas de nouvelle recherche bibliographique.
