# Kernel-R — arbitrage de l'incrément 10 : isolement, holonomie et domaine de réparation

11 décembre 2026. Suite à l'arbitrage transmis par Nicolas. Ce texte préserve la distinction entre faits démontrés, contrôles et conjectures. Il complète les [incréments 09](Kernel-R-increment-09-commutateur-conflit-unique.md) et [10](Kernel-R-increment-10-reparation-sylow.md). Aucun résultat de résolution de P contre NP.

## 1. Isolement à rayon trois — démonstration corrigée

Source : [HOST-MAP, §§1.13, 3.7–3.8, PR #56 fusionnée](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md). Fixer un hôte simple 3-uniforme 4-régulier tel que

    |N(D)| >= (11/4)|D| pour |D| <= κn.

Par double comptage, |∂₁D| >= 2|N(D)| - 4|D| >= (3/2)|D|. Toute ligne qui rencontre exactement une variable modifiée change nécessairement de produit, car la loi du groupe est latine.

**Lemme déterministe.** Supposons κn >= 2. Pour tous W,Z, si 0 < d_H(F_H(W),F_H(Z)) <= 3, alors d_H(W,Z) > κn.

Preuve. Si d=|D|=1, quatre lignes changent exactement. Si d=2, |N(D)| est entier et au moins 6 ; donc |∂₁D| >= 2·6 - 8 = 4. Si 3 <= d <= κn, alors |∂₁D| >= 3d/2 >= 9/2 > 3. Les trois cas excluent la petite distance. ∎

Correction de la formulation initiale : deux lettres peuvent partager deux lignes même sur un hôte simple satisfaisant l'expansion, et il n'est pas nécessaire de prétendre que six lignes changent. Quatre suffisent. En particulier, une réparation d'une seule ligne est globale pour tout ancien vécu W, indépendamment de la loi plantée.

**Corollaire planté.** Supposons en outre les hypothèses du théorème de rigidité robuste de §3.8, et αm >= 3. Sur un bon hôte, pour W dans l'ensemble G_H de masse au moins 1-exp(-γn/2), tout Z tel que t=d_H(F_H(W),F_H(Z)) <= 3 vérifie

    d_H(W,Z) <= 2t/3 <= 2.

C'est la version **non poncturée** de la rigidité, plus forte ici que d<=2t. Par le lemme déterministe, t ne peut pas valoir 1, 2 ou 3. Pour t=0, la rigidité impose Z=W. Ainsi, sur G_H,

    B_H(F_H(W),3) ∩ Im F_H = {F_H(W)}.

Cette conséquence est sur papier, donnée la rigidité arbitrée de #56. Elle n'est pas une nouvelle preuve du comptage sur les hôtes aléatoires. Le résultat est asymptotique : κ <= κ₀ ≈ 5·10⁻¹⁰ dans l'expansion utilisée, α=κ³/100, γ=κ²/100 ; conserver explicitement αm>=3. En particulier, ne pas annoncer une garantie pratique aux petites tailles.

**Conséquence de portée.** Pour un W planté typique, toutes les véritables modifications d'une, deux ou trois lignes sont NON. L'algorithme de l'incrément 10 n'est donc pas un mécanisme d'inversion plantée par voisins valides. Son domaine non trivial est celui des anciens vécus atypiques sur bons hôtes, et des hôtes construits ; la rigidité en moyenne ne tranche pas ces entrées adversariales. Par exemple, le mot tout-identité possède les 21 témoins constants d'ordre divisant trois (il peut aussi en posséder d'autres).

## 2. Arbitrage des relèvements de Sylow

Les faits locaux signalés par Nicolas sont corrects :

- L'équation relative exacte est F_H(hW)_j F_H(W)_j⁻¹ = h_a Ad(W_a)(h_b) Ad(W_aW_b)(h_c).
- Les centralisateurs des éléments non triviaux d'A5 sont V4, C3 et C5, et sont précisément leurs Sylow uniques. Leurs nombres sont 5, 10 et 6, donnant les dimensions 10 sur F2, 10 sur F3 et 6 sur F5.
- Le module d'ordre deux s'identifie au module des cinq directions nilpotentes de l'incrément 05 : chaque Sylow 2 est le groupe additif d'une droite de matrices nilpotentes sur F4. La conjugaison SL2(F4) permute ces droites par isomorphismes F4-linéaires. Il s'agit de F4^5 vu comme espace F2^10, pas d'une identification de corps.
- Pour trois facteurs transportés, les trois sommes sont nulles si et seulement si leur produit vaut e et qu'ils commutent deux à deux. La condition d'au plus un summand de Sylow actif par sommet reste indispensable.

Le filtrage par support est une contrainte à 21 étiquettes, pas une simple élimination linéaire. Les deux couleurs des incréments 07–09 en sont une obstruction dans les familles construites à grande nullité. La NP-complétude du sous-problème à support imposé ne doit pas être présentée comme celle de tout solveur de réparation sans vérifier une réduction distincte. La nouvelle réduction à un seul port sur des hôtes simples 4-réguliers, proposée par Nicolas via le commutateur, reste à arbitrer séparément (détails complets non fournis).

**Contrôle du théorème de nullité uniforme.** Pour W=e^n, L₃(W) est dix copies de la matrice d'incidence M sur F3. Tout x_v=c constant, c dans V₃, satisfait L₃(W)x=3c=0. Donc dim ker L₃(e^n)>=10 et nécessairement K₃>=10. Sur les hôtes où ker_F3 M est exactement l'espace des constantes (§1.13), cette nullité est exactement 10. Les vecteurs constants encodant des éléments d'ordre 3 donnent les twists de groupe ; les autres vecteurs constants restent des solutions linéaires mais ne passent pas nécessairement le filtre de support. La borne uniforme de l'incrément 10 n'est pas une borne de nullité zéro.

## 3. Holonomie : condition exacte à support et exceptions fixés

Nicolas propose d'étudier si toute réparation non triviale exige b=Θ(n) lignes visibles non commutatives, en dehors des anciens vécus à holonomie dégénérée. Voici la partie déterministe de cette idée.

Fixer W, un support D non vide des corrections, et un ensemble T de lignes visibles autorisées non commutatives. Omettre T et le port modifié j*. Sur les lignes restantes, une ligne qui rencontre D exactement une fois rend le support impossible. Pour chaque ligne qui rencontre D au moins deux fois, les facteurs transportés non triviaux doivent appartenir au même Sylow. Pour le sommet v dans la ligne j, noter p_{j,v} le préfixe de W devant v (e, W_a, W_aW_b selon la position). Si P_v désigne le Sylow de la correction en v, la relation exacte sur les étiquettes est

    Ad(p_{j,v})(P_v) = Ad(p_{j,w})(P_w),
    P_w = Ad(p_{j,w}⁻¹ p_{j,v})(P_v).

Construire un multigraphe sur D en reliant les variables actives de chaque ligne conservée par une étoile (deux arêtes si trois variables sont actives). L'arête v→w porte le transport g=p_{j,w}⁻¹ p_{j,v}, l'arête inverse g⁻¹. Un chemin composé transporte le Sylow par conjugaison du produit ordonné des transports.

Dans chaque composante, choisir une racine v₀ et un arbre couvrant. Les étiquettes de tout le monde sont déterminées par P_{v₀}. Chaque arête hors arbre impose que P_{v₀} soit normalisé par l'holonomie du cycle fondamental correspondant. Par conséquent les étiquettes cohérentes existent si et seulement si, dans chaque composante, il existe un Sylow P parmi les 21 qui est normalisé par toutes les holonomies de base.

Preuve : nécessité par transport sur les cycles. Pour la suffisance au niveau des étiquettes, transporter P sur les chemins de l'arbre ; la normalisation sur chaque cycle fondamental garantit précisément les arêtes restantes. Cela ne garantit pas encore des corrections non nulles dont les sommes s'annulent, ni le produit sur T et j*. Les coefficients et la vérification des produits restent nécessaires.

Le filtre d'étiquettes se calcule en O(n+m) opérations de groupe pour D,T fixés : parcours de l'arbre, test des 21 Sylow pour les holonomies. Il peut aussi retourner la liste des choix de Sylow pour la racine de chaque composante. Ce n'est pas une recherche polynomiale sur D,T inconnus.

Les normalisateurs ont respectivement les types A4, S3, D5, et les indices 5, 10, 6. **Ne pas multiplier les indices sur les cycles sans preuve de la loi jointe des holonomies.** Les cycles partagent des lettres de W, et le support D et l'ensemble T peuvent dépendre de W et du nouveau vécu. De plus, conditionner un W uniforme sur l'existence d'une réparation à rayon 1–3 sélectionne précisément un événement rare (cf. §1). On ne peut pas invoquer une indépendance de W après ce conditionnement. Pour W=e^n, tous les transports sont l'identité, et ce filtre d'étiquettes ne crée aucune perte par cycle.

## 4. Un paramètre exact de non-commutation

Pour une réparation Z=hW, encoder x_p=E_p(h). Définir le syndrome groupé S={j : il existe p avec (L_p(W)x_p)_j≠0}. Sur une ligne visible, le produit est e ; le lemme local dit donc j∈S si et seulement si cette ligne est non commutative. Sur le port réellement modifié, j*∈S car une somme nulle dans les trois modules impliquerait le produit e. Ainsi

    b = |S|-1.

Le prochain objectif peut s'énoncer en termes de poids des syndromes des réparations exactes, mais il faut toujours imposer les vrais produits sur les lignes de S. Cette identité seule n'est pas un algorithme de recherche de syndrome.

## 5. Questions encore ouvertes et statuts

- **Établi sur papier, sous l'expansion et la rigidité de #56 :** isolement à rayon 3 pour les W typiques ; distance globale de toute réparation d'au plus trois lignes, même pour W adversarial.
- **Établi localement :** transports, classification des Sylow, relèvements et condition d'holonomie à support/exceptions fixés ; K₃>=10.
- **À arbitrer :** comptage de nullité uniforme de l'incrément 10, sa réalisation générale, et le gadget de réparation à un seul port annoncé par Nicolas. Les contrôles finis sont archivés dans le script de l'incrément 10, pas reproduits intégralement lors de ce commit.
- **Ouvert :** formuler une loi de holonomies adaptée aux W réparables atypiques et montrer, ou réfuter, une borne b linéaire sur une classe précisément quantifiée. L'absence typique de réparations ne prouve pas une telle borne conditionnelle. Si b est borné et les nullités sont bornées, l'algorithme de l'incrément 10 est complet pour cette classe ; si b est linéaire, sa borne de coût ne devient pas une borne pour tous les algorithmes.

L'objectif constructif universel (réparer un port quand une solution existe) reste ouvert. Rien ici ne prouve P=NP, P≠NP ou NP⊄P/poly.
