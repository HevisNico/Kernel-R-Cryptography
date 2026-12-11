# Kernel-R — incrément 12 : fonds arbitraires, quotient des complétions et plafond des projections localisées

11 décembre 2026. **Note pour arbitrage ; P contre NP reste ouvert.** Réponse au lemme d'encodage macroscopique proposé par Nicolas : fixer toutes les sorties sauf celles d'un ensemble S de taille o(m) et chercher 2^{Ω(|S|)} témoins deux à deux distants de plus de κn. Ce lemme est incompatible avec le comptage conjoint de §3.7. On montre de plus une décomposition en un nombre constant de branches extérieures et un décodeur NC¹ pour tout fond fixé, même atypique et non fermé. Aucune hypothèse de témoin planté typique n'intervient dans ces nouvelles déductions.

## 0. Références, hypothèses et quantificateurs

On utilise [HOST-MAP.md au commit 62b52ae de la PR #56](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md#L2608-L2624), §3.7, « Exact decoding in a Hamming ball », ainsi que le peeling parallèle de l'incrément 11. Le résultat de comptage conjoint est donné dans le dépôt ; nous ne refaisons pas son arbitrage probabiliste ici. Les déductions ci-dessous sont déterministes, sous ses hypothèses explicites.

H est simple, 3-uniforme, 4-régulier et ordonné ; G=A5, q=|G|=60, m=4n/3. Pour T⊆V, N(T) désigne les lignes incidentes à T, et ∂₁T celles qui rencontrent exactement un sommet de T. On distingue la distance de Hamming sur les lettres cachées et celle sur les lignes publiques, toutes deux notées d avec domaine explicite.

- (E) Pour tout T de taille ≤κ₀n, |N(T)|≥11|T|/4, donc |∂₁T|≥3|T|/2.
- (J) Il existe des constantes δ>0, ρ=κ₀/4, K indépendantes de n telles que, pour **tout** centre y₀∈G^m, toute famille de témoins deux à deux à distance >ρn dont les images appartiennent à B(y₀,δn) a au plus K membres. C'est le « Joint count » de §3.7, qui donne une constante double exponentielle. Cette propriété est simultanée sur tous les centres, y compris les centres adversariaux hors de l'image.

Les deux propriétés sont annoncées w.h.p. sur le même modèle d'hôtes du dépôt ; on prend leur intersection. Les constantes sont asymptotiques et non pratiques. Fixer S⊆[m], s=|S|≤min(δ,κ₀/2)n. Pour la preuve de fermeture on suppose κ₀n≥4 ; c'est sans effet sur la conclusion asymptotique. Fixer un fond y°∈G^{[m]\S} quelconque, sans hypothèse sur son origine. Définir

    Z(S,y°)={z∈G^n : F_H(z)|_{[m]\S}=y°}.

Le sous-cube public correspondant est C(S,y°)={y∈G^m : y|_{[m]\S}=y°}. Il est contenu dans la boule de rayon s autour de n'importe quel prolongement y₀ de y°. S et y° peuvent être choisis après H. Pour les circuits non uniformes, H,S,y° sont fixés avant la lecture de y|_S ; c'est essentiel.

## 1. Réponse au lemme d'encodage proposé

**Corollaire 1 (immédiat de J).** Toute famille dans Z(S,y°) de témoins deux à deux à distance >ρn a cardinal ≤K. En particulier, avec le κ₀ de (E), la proposition de 2^{Ω(s)} témoins deux à deux à distance >κ₀n est fausse pour s→∞, s=o(n). Le même argument s'applique si le seuil de séparation demandé est supérieur ou égal à ρn. Pour un seuil positif plus petit, il faut la version du comptage conjoint paramétrée à ce seuil ; nous n'en changeons pas silencieusement les constantes.

Preuve. Toutes les images sont à distance ≤s≤δn de y₀ ; appliquer (J). ∎

Il ne s'agit pas d'une borne sur le nombre total de témoins de Z(S,y°), qui peut être exponentiel en s à cause de petites modifications. Ni d'une borne sur le nombre de différents fonds atypiques possibles. La masse exceptionnelle de §3.8 n'est pas utilisée. Un fond identité ou un fond comportant des collisions est traité de la même façon.

## 2. Fermeture géométrique de S, indépendante des témoins

**Lemme 2.** On peut calculer à partir de H,S seuls un ensemble C de variables et un ensemble M de lignes tels que

    M=S∪N(C),     |C|≤4s/3,     |M|≤s+2|C|≤11s/3,

et tout sommet hors C est incident à au plus une ligne de M.

Preuve. Initialiser C=∅, M=S. Tant qu'un sommet v hors C est incident à au moins deux lignes de M, ajouter v à C et toutes ses lignes à M. Chaque ajout marque au plus deux nouvelles lignes. Donc à chaque étape M=S∪N(C) et |N(C)|≤|M|≤s+2|C|. Tant que |C|≤κ₀n, (E) donne 11|C|/4≤s+2|C|, donc |C|≤4s/3. Le procédé ne peut pas sortir du domaine de (E) : à une étape où |C|=⌊κ₀n⌋, la borne |C|≤4s/3≤2κ₀n/3 serait contradictoire pour κ₀n≥4 (au cas limite κ₀n=4, elle l'est aussi). Les ajouts étant unitaires, la borne est valable à la fin. La condition d'arrêt donne la dernière propriété. ∎

Un compteur par sommet et une file des sommets ayant deux lignes marquées suffisent, pour O(n+m) opérations. On ne choisit pas les marques à partir d'une erreur ou d'un témoin. Une règle de choix déterministe (par exemple l'ordre des indices) rend la fermeture reproductible.

## 3. Quotient exact : un nombre constant de configurations extérieures

**Théorème 3.** Sous (E),(J), pour tous S,y° comme ci-dessus, il existe au plus K restrictions distinctes des témoins de Z(S,y°) à V\C. Si deux restrictions sont différentes, elles diffèrent sur plus de κ₀n coordonnées. Si elles sont égales, les deux témoins diffèrent sur au plus min(|C|,2s/3) coordonnées.

Preuve. Pour z,z'∈Z(S,y°), poser D={v∉C : z_v≠z'_v}. Supposons 0<|D|≤κ₀n. Une ligne dans ∂₁D\M ne rencontre pas C (N(C)⊆M), contient exactement un désaccord entre les témoins et se trouve hors S (S⊆M). Par la propriété latine, les produits doivent différer sur cette ligne, contradiction au fond commun. Donc ∂₁D⊆M. Mais chaque v∈D touche au plus une ligne de M, d'où |∂₁D|≤|D|, en contradiction avec |∂₁D|≥3|D|/2. Par conséquent D=∅ ou |D|>κ₀n.

Choisir un représentant de Z(S,y°) pour chaque restriction extérieure distincte. Ces représentants sont deux à deux à distance >κ₀n≥ρn et leurs images sont dans la boule de §0 ; (J) borne leur nombre par K. Dans une même restriction, la distance totale entre deux témoins est au plus |C|≤4s/3≤κ₀n. Leurs produits diffèrent sur au plus s lignes. Toute ligne rencontrant exactement un désaccord total change de produit ; (E) donne donc s≥3d(z,z')/2. ∎

En particulier, Z(S,y°) est une union disjointe d'au plus K branches extérieures, chacune de diamètre ≤2s/3, et les branches sont séparées de >κ₀n jusque dans leur restriction à V\C. Le résultat est plus structurel que la seule borne sur les fibres. La région C dépend de S seulement, pas de y°, et S n'a pas besoin d'être une région fermée. Il n'y a pas d'hypothèse d'holonomie, d'identité du fond, ni de typicité de W.

Chaque branche contient au plus 60^{|C|} témoins et au plus 60^s, car, pour un mot public complet y et une restriction extérieure fixée, le peeling ci-dessous donne au plus un témoin. Donc |Z(S,y°)|≤K·60^{min(s,|C|)}. Cette borne totale n'exclut pas une croissance exponentielle en s à petite distance ; c'est le quotient des branches lointaines qui est constant.

## 4. Décodeur à fond arbitraire fixé, de taille O(K(s+1))

**Théorème 4 (non uniforme).** Fixer H,S,y°, satisfaisant les hypothèses précédentes. Restreinte à C(S,y°), l'appartenance à Im F_H possède un circuit booléen à fan-in deux de taille O(K(s+1)), profondeur O(log(s+2)+log(K+1)). Le même résultat vaut pour Im F_H\E_H, où E_H est la partie des mots possédant un témoin dans un sous-groupe propre. Le circuit peut aussi calculer les lettres intérieures d'un témoin compatible, ou, sur la promesse de complétion unique d'une ligne de S, la lettre effacée. Les constantes dépendent de G et K, pas de n. Si on exige d'écrire l'intégralité d'un témoin de n lettres, compter naturellement aussi ses n sorties et les constantes extérieures.

Preuve. S'il n'existe aucun témoin compatible avec le fond, prendre le circuit constant 0. Sinon, incorporer au circuit les k≤K restrictions extérieures de §3. Ce sont des constantes non uniformes ; **aucun algorithme polynomial pour les trouver n'est affirmé**.

Pour chaque restriction, traiter C comme ensemble initial de variables inconnues. À tout tour avec D⊆C restant, |∂₁D|≥3|D|/2, et chaque variable a quatre lignes. Au moins 3|D|/8 variables sont calculables simultanément par une équation contenant exactement une inconnue. Les opérations inverses de groupe sont de taille/profondeur constantes. Choisir les lignes déterminantes et le calendrier à partir de H,C seuls : le nombre de tours est O(log(|C|+1)), et chaque variable est calculée une seule fois. Tous les seconds membres utilisés sont soit des entrées y_j pour j∈S, soit des constantes du fond. On ne calcule pas une nouvelle fermeture dépendant de ces entrées.

Vérifier ensuite les lignes de M=S∪N(C), puis faire un OU équilibré sur les k résultats. Les autres lignes sont satisfaites par construction : elles sont hors S, ne rencontrent pas C et les lettres extérieures sont celles d'une restriction réellement compatible avec le fond. Le nombre de lignes vérifiées est O(s+1), de même que le nombre d'opérations de peeling. Si une solution existe dans une branche, tous ses blocs intérieurs sont imposés par induction sur le calendrier. Réciproquement, l'acceptation de la vérification donne un vrai témoin. Cela justifie l'exactitude et la borne de taille.

Pour E_H, pré-calculer pour chaque restriction et chaque sous-groupe maximal P si les lettres hors C sont toutes dans P. Il reste à tester les lettres de C, par des tests locaux et une conjonction équilibrée. Un témoin dans un sous-groupe propre est dans l'un des 21 maximaux. Prendre le OU des branches acceptées vérifiant ce test, puis calculer Im F_H\E_H. Pour une ligne effacée dans S, évaluer les 60 valeurs candidates, garder les complétions acceptées, et retourner l'unique lettre sur la promesse (ou l'ensemble de complétions). Le coût est multiplié par une constante. ∎

Ce théorème est un renforcement localisé de §3.7 (existence de décodeurs non uniformes dans les boules) et de l'incrément 11 (peeling sur fond identité et région fermée). Le gain est le calendrier commun et la taille proportionnelle à s, avec une liste constante de configurations extérieures pour tout le sous-cube. En revanche, il ne transforme pas le décodeur en un algorithme uniforme prenant y° variable. La difficulté de localiser les bonnes configurations extérieures peut être toute la difficulté du problème.

## 5. Conséquences exactes pour les réductions

### 5.1. Projection à fond fixé, même atypique

Pour une famille fixée de bons hôtes H_n de taille polynomiale en la longueur N de l'entrée SAT, supposons que pour chaque N une projection π_N envoie toutes les entrées dans un seul sous-cube C(S_N,y°_N), avec s_N≤min(δ,κ₀/2)n. Le théorème 4 et la composition des circuits donnent SAT∈NC¹ non uniforme si π_N est une réduction exacte de SAT. Le même résultat vaut pour une réduction vers Im F_H\E_H. En particulier, tout s_N=o(n) est couvert pour n grand.

Ce n'est pas une impossibilité absolue de telles projections : NP⊆NC¹ non uniforme n'est pas connu faux. C'est une limite conditionnelle précise de cette architecture. Pour une réduction générale calculable en temps polynomial au lieu d'une projection (ou d'une réduction NC¹), la composition ne donne que P/poly, pas NC¹.

Une union de N^{O(1)} sous-cubes fixés de cette taille est également traitable en NC¹ non uniforme : tester, pour chaque sous-cube, que les coordonnées hors S coïncident avec son fond, puis appliquer le circuit de cette branche. Agréger par OU équilibré. Taille polynomialement bornée, profondeur O(log N) pour n≤poly(N). Cette variante nécessite de couvrir les images de toutes les entrées auxquelles on applique le décideur ; elle ne prétend pas produire la couverture efficacement.

### 5.2. Projections randomisées localisées

Supposons une réduction randomisée à erreur unilatérale de SAT, sur un hôte fixé H_{n(N)}, avec succès ≥1/poly(N) sur chaque OUI et jamais de fausse acceptation sur les NON. Supposons que, pour chaque graine r, π_{N,r} soit une projection et que sa gamme soit contenue dans un sous-cube fixé C(S_{N,r},y°_{N,r}) de la taille autorisée. Ces fonds peuvent dépendre de r, mais pas de l'entrée SAT une fois r fixé.

Pour chaque graine on dispose, par le théorème 4, d'un circuit NC¹ non uniforme reconnaissant exactement l'image de la projection. Tirer T=poly(N) graines indépendantes pour rendre la probabilité d'échec sur une entrée OUI inférieure à 2^{-N-1}. Une union sur au plus 2^N entrées fixe une liste de graines valable pour toutes les entrées. Le OU des T circuits associés est toujours NC¹ non uniforme. Aucune indépendance des témoins n'est supposée. Cette preuve est le retrait non uniforme de l'aléa à erreur unilatérale ; l'isolation d'un témoin n'est pas nécessaire pour elle.

Ainsi randomiser le fond sans augmenter la taille du support variable ne permet pas, par lui-même, de dépasser ce plafond. Si NP n'est pas inclus dans NC¹ non uniforme, une réduction par projections de cette forme doit sortir de cette fenêtre (par exemple faire varier une fraction linéaire des lignes) ou changer l'architecture. L'assertion est conditionnelle à cette non-inclusion, pas un théorème d'impossibilité inconditionnel. Une réduction isolante randomisée macroscopique sans restriction de sous-cube reste ouverte.

### 5.3. Ce que donnerait la réduction générale proposée par Nicolas

Si une réduction randomisée de SAT à l'image d'une famille fixée de bons hôtes de taille polynomiale existe, avec erreur bornée ou succès unilatéral inverse polynomial, et si ces images sont dans P/poly, la composition et l'amplification suivie d'un choix non uniforme de graines impliquent NP⊆P/poly. La réciproque de la borne d'image provient du langage IMG∈NP, en fixant H par conseil polynomial. Cela concerne les familles précises d'hôtes ciblées et les quantificateurs de la réduction ; une affirmation w.h.p. sur toutes les familles demande la version correspondante de la réduction.

Pour obtenir NP⊆BPP plutôt que P/poly, il faut en plus que la réduction et le solveur soient uniformes, sans dépendance d'une famille d'hôtes non calculable en temps polynomial (ou disposer d'un échantillonnage uniforme avec succès approprié). Un hôte fixé pour chaque longueur peut constituer du conseil ; sans cette précision, on ne doit pas conclure NP⊆BPP.

Le nombre borné de témoins donne une classe à ambiguïté constante sur les bons hôtes. Il ne prouve pas qu'une réduction déterministe soit impossible. Il ne prouve pas davantage une borne supérieure coAM ou SZK. Nous n'utilisons pas ici de résultat de Dell–Kabanets–van Melkebeek–Watanabe et n'en avons pas vérifié l'énoncé exact. Toute déduction d'un effondrement uniforme de PH depuis des classes avec conseil doit préciser les hypothèses et le théorème utilisé ; aucune telle déduction n'est démontrée dans cette note.

Même si une réduction est isolante, les garanties de rigidité plantée, d'isolement et de produit direct sont des résultats sur leurs distributions d'entrée propres : unicité ne signifie pas uniformité du témoin. Les transférer aux instances adversariales de SAT exige un argument distributionnel distinct. L'équivalence du filtre d'holonomie avec la résolubilité d'un groupe de transport concerne ses étiquettes, pas la résolution générale des contraintes ; elle ne force pas toute réduction à utiliser une holonomie égale à A5.

## 6. Prochaine question réellement ouverte

La proposition de nombreux témoins lointains au-dessus d'un **même fond fixé hors d'un ensemble sous-linéaire S** a une réponse négative sur les bons hôtes (pour un seuil de séparation couvert par J et s croissant). Même des fonds atypiques ne peuvent contourner le quotient constant ni le décodeur local. Cependant, les branches extérieures peuvent changer lorsque le fond varie lui-même sur une famille exponentielle de données ; cette liberté n'est pas bornée par le théorème 3 pour un fond unique.

Il reste deux directions distinctes :

- Constructive/complétude : trouver une réduction isolante globale où les données variables ne sont pas confinées à une petite collection de fonds localisés et où la cohérence macroscopique porte effectivement les clauses. Aucun gadget de ce type n'est construit ici.
- Algorithmique/borne supérieure : calculer uniformément les restrictions extérieures de §3 lorsque le fond fait partie de l'entrée, ou trouver une manière de certifier leur exhaustivité. Le théorème n'en fournit pas le moyen. Le fait qu'il y en ait au plus K n'est pas une procédure pour les énumérer.

La variante « 3-SAT à signes adversariaux sur un hypergraphe fixé aléatoire » utilise une relation non latine. La preuve de peeling et le comptage conjoint de cette note ne se transfèrent pas automatiquement. Son statut n'est pas réexaminé ici.

**Statut :** déductions sur papier sous (E),(J), non uniformes pour les décodeurs à fond fixé ; ni nouvelle simulation ni compilation Lean, aucune modification GitHub dans cette passe. Le comptage conjoint est repris de #56, pas revendiqué comme nouveau résultat. Aucun verdict sur l'existence de la réduction randomisée générale, coAM/SZK, NP⊄P/poly ou P=NP.
