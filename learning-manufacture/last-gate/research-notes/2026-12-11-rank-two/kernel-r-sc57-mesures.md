# Kernel R — Mesures sur SC(ψφ) près de 4,26

**11 décembre 2026.** On teste le problème binaire à deux directions avec **une paire fournie ayant exactement un conflit**. La densité $m/n$ concerne la 3-CNF source $φ$ ; le commutateur augmente le nombre de variables et de clauses. Les témoins trouvés sont vérifiés sur le système de conflits lui-même. Toutes les mesures ci-dessous sont des exécutions, sans simulation du nombre de nœuds.

## Résultats appariés

Chaque ligne compte des instances. Les deux dernières colonnes comptent exclusivement des témoins vérifiés ; les autres tentatives rendent INCONNU. Le verdict de référence est donné par deux exécutions de Z3 4.13.3.0, l’une sur $φ$, l’autre sur le système de conflits. Les verdicts coïncident pour chaque instance.

| Variables de $φ$ | Clauses de $φ$ | Instances | SAT | UNSAT | Témoins directs | Témoins après élimination |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 34 | 12 | 11 | 1 | 9 | 11 |
| 12 | 51 | 12 | 11 | 1 | 10 | 11 |
| 16 | 68 | 12 | 7 | 5 | 3 | 7 |
| 24 | 102 | 12 | 10 | 2 | 4 | 10 |
| 32 | 136 | 12 | 7 | 5 | 4 | 7 |
| 64 | 273 | 6 | 2 | 4 | 0 | 2 |
| 96 | 409 | 6 | 4 | 2 | 0 | 4 |
| 128 | 545 | 6 | 3 | 3 | 0 | 2 |

**Séquence des expériences.** Le premier lot comprend 60 formules, cinq tailles de 8 à 32, quatre structures par taille et trois tirages de signes par structure. Avant le premier run, les graines, le budget et les critères ont été fixés dans un fichier local (empreinte SHA-256 `4f2ba8c1f273e88939f80151ff9e8cd26327398d96b4c6077a3c725472344735`). Le premier test direct, avec une graine de recherche différente pour chaque tirage de signes, donne 31/46 témoins. Le solveur exact de Kernel R, limité à 64 nœuds par entrée, atteint son plafond 60 fois. Il ne rend donc aucun verdict sur ce budget. Une interruption n’est jamais enregistrée comme NON. La mesure ne donne pas sa pente de résolution complète.

Après ces résultats, un contrôle apparié a été ajouté sur les mêmes formules : même graine de recherche entre bras et entre signes d’une même structure, et même maximum de changements de variable. Ce contrôle, qui alimente le tableau, donne 30/46 directement et 46/46 après élimination. Il est exploratoire sur ce premier lot. Les trois dernières tailles correspondent ensuite à un lot **neuf**, de deux structures et trois signes par taille, avec le même algorithme et la même règle de budget, sans remplacement. Le solveur exact Kernel R à 64 nœuds n’a pas été relancé sur ce second lot.

**Vérification sur le lot neuf.** Parmi 18 entrées, Z3 trouve 9 SAT. La réparation directe en retrouve 0 et l’élimination 8. En tout, les deux appels de référence décident les 78 entrées, dont 55 SAT et 23 UNSAT. Pour les 24 entrées de 8 et 12 variables, le verdict sur la formule source a aussi été revérifié par énumération exhaustive. Pour les autres NON, on a l’accord du même moteur sur deux encodages ; aucun certificat UNSAT indépendant n’a été rejoué.

**Échec SAT reproductible.** À 128 variables, structure 0, tirage de signes 2 (indices à partir de zéro), les deux bras atteignent 54 080 changements sans témoin. Z3 fournit un témoin vérifié directement sur SC. Empreinte de la formule : `f74e0c6a40ebb50f17420eac6f2423c8ce878fecf3c9923187f18e0d294994bb`.

## Ce qui varie et ce qui reste fixé

Pour chaque structure, chaque clause tire uniformément trois variables distinctes en ordre. Une même clause non signée peut réapparaître dans une autre ligne. Les signes sont ensuite tirés indépendamment, sans rejeter les duplications. La réduction de la [PR 57, incrément 08](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be7fa4cb1f96e92017eddc5b3af7d19ed292babb/learning-manufacture/last-gate/research-notes/2026-12-11-rank-two/Kernel-R-increment-08-reparation-et-quotient.md) remplace chaque clause par deux clauses commutées et en ajoute quatre qui forcent $s=1$. Pour chaque clause de $ψ$, trois sélecteurs bleus de somme 1 servent à choisir un littéral vrai ; interdire « bloqueur rouge actif et sélecteur bleu actif » donne trois conflits potentiels. Il y a donc $n+m+3$ variables de $ψ$, $2m+4$ clauses et $3(2m+4)$ contraintes de conflit après paramétrage. L’initialisation rouge à zéro sélectionne le premier littéral vrai dans chaque clause, ou le premier tout court s’il n’y en a aucun : exactement un conflit, vérifié à chaque fois.

Entre les trois tirages de signes d’une structure, **les parties linéaires des deux formes affines de chaque conflit sont identiques, ligne par ligne**. Nous l’avons vérifié par leur empreinte. Seules certaines constantes rouges changent. C’est un contrôle sur le système SC compact après élimination des gadgets, et non une exécution sur le circuit physique A₅ régularisé, ni une campagne sur les hôtes aléatoires de la PR. On change à la fois de taille et de structures entre les lignes du tableau. Les trois signes d’une structure ne sont pas trois tirages de structures indépendants.

Sur 26 structures, 16 donnent à la fois des SAT et des UNSAT quand seuls les signes changent. L’échantillon ne permet pas une loi asymptotique de temps ni un taux de succès garanti.

## Ce que les algorithmes reçoivent

- **Solveur Kernel R exact, premier lot.** Le programme précédent reçoit les paires de formes affines paramétrées. Le code est inchangé sauf l’arrêt après 64 nœuds. Ce programme n’utilise pas la paire initiale pour guider son branchement.
- **Réparation directe.** On utilise la structure connue des sélecteurs de clause. Pour des rouges donnés, les bleus peuvent satisfaire toutes les clauses qui ont un littéral vrai. La recherche choisit une clause fausse uniformément, puis retourne un de ses trois bits : une fois sur deux au hasard, sinon parmi ceux qui minimisent le changement du nombre de clauses fausses. La première tentative part de la paire à un conflit ; les trois suivantes repartent de rouges aléatoires. Chaque tentative a au plus $20(n+m+3)$ changements. Ce budget, l’évaluation des clauses et les mises à jour sont polynomiaux. L’échec au budget donne **INCONNU**, y compris sur une formule satisfaisable. Ce n’est pas un algorithme de décision à temps polynomial.
- **Élimination et relèvement.** Les deux clauses de chaque gadget de $ψ$ sont identifiées d’après les positions publiques du compilateur et redonnent ses trois littéraux sources. On applique exactement la même recherche à $φ$, avec le budget du bras direct, puis on relève toute affectation par $s=1$, $p=q=0$, et $t_i=0$ si le premier littéral est vrai, $t_i=1$ sinon. On construit les sélecteurs, puis on vérifie les clauses et chaque contrainte de conflit sur $SC(ψ_φ)$. Cette procédure exploite la provenance publique des gadgets. Elle n’est pas un décompilateur pour deux espaces affines arbitraires. Les graines identiques n’imposent pas de trajectoires identiques aux deux recherches.
- **Référence.** Z3 a cinq secondes maximum par appel. Il reçoit soit les clauses sources, soit directement les implications du système SC avec deux sélecteurs libres et un troisième de parité imposée par clause. Chaque témoin SAT retourné pour SC est relu sur les paires de masques. Les durées enregistrées pour Z3 couvrent la lecture des contraintes et la décision, hors extraction du modèle. Les durées de réparation excluent l’encodage et la vérification finale. Une mesure de temps par run sur la machine de travail ; ces temps ne constituent pas une comparaison normalisée des implémentations.

## Interprétation pour P contre NP

Réussir sur les pigeonniers explicites s’explique déjà par le comptage. Réussir sur cet échantillon de 3-CNF aléatoires serait un résultat expérimental sur cette distribution et ce budget. Pour déduire $P=NP$ d’une sous-famille de SC, il faut une réduction polynomiale de tout 3-SAT vers cette sous-famille **et** un algorithme déterministe exact à temps polynomial garanti sur toutes ses entrées. Le nombre 4,26 ou le fait qu’une famille soit difficile pour un solveur déterminé n’établissent pas ces deux propriétés. Ici, l’expérience mesure surtout le coût du commutateur pour une réparation locale. Elle ne sert pas à ajuster une courbe de complexité en ignorant les INCONNU.

## Données, protocole et scripts de reproduction

Les trois CSV sont inclus ci-dessous. Python 3.12.16 sur x86-64, bibliothèque native Z3 4.13.3.0. Pour reproduire en dehors de ce fichier, placer les blocs de code aux chemins relatifs indiqués, dans un nouveau dossier. Les trois scripts se lancent dans l’ordre `bench/run.py`, `bench/paired.py`, `bench/holdout.py`. Ils écrivent leurs CSV à côté des scripts. Les temps dépendent de la machine. Le module du commutateur reproduit la fonction exacte utilisée de la PR, seule fonction de ce module appelée par ces scripts.

<details><summary>results.csv</summary>

```text
n,m,shape,sign,npsi,mpsi,pairs,affine_shape,phi_sha256,initial_conflicts,phi_reference,phi_ms,sc_reference,sc_ms,exact,nodes,exact_ms,repair,flips,repair_ms
8,34,0,0,45,72,216,f87ae761fd1829c47e59b12f71ef234536f9e82509659f5b2d41d4648a7a5845,ed52b87181ccd31c5bed6d0df636c694e27c3b50ea8bc45642e04d50116619ba,1,SAT,7.467,SAT,2.344,UNKNOWN,64,17.776,SAT,1047,4.431
8,34,0,1,45,72,216,f87ae761fd1829c47e59b12f71ef234536f9e82509659f5b2d41d4648a7a5845,ed240064f7ac758437dc685adb8cf8ddfafca10fb5d3d81d615b32406f4def77,1,SAT,1.236,SAT,1.454,UNKNOWN,64,12.66,SAT,1547,6.958
8,34,0,2,45,72,216,f87ae761fd1829c47e59b12f71ef234536f9e82509659f5b2d41d4648a7a5845,a2bdfaaa17906c531905d5ac7e0edcb18ec7580ac766e63f224f79349ef445ca,1,SAT,0.733,SAT,1.398,UNKNOWN,64,13.598,SAT,661,3.244
8,34,1,0,45,72,216,a5f8721dcf4cb9554e4df755ee7cb3a0a4e5d11bc1e12f7c8506fd9e10bdcc94,2153d9ff35b7651d3863b3ad534f6bbf37ea1031a597b060dfce87386c42aeb9,1,SAT,0.859,SAT,1.312,UNKNOWN,64,13.1,SAT,1377,5.753
8,34,1,1,45,72,216,a5f8721dcf4cb9554e4df755ee7cb3a0a4e5d11bc1e12f7c8506fd9e10bdcc94,26e481cc36e5db5495e2308b229bf70ace60897de32eedf82f2988067586f5c1,1,SAT,0.89,SAT,1.287,UNKNOWN,64,13.003,SAT,454,2.11
8,34,1,2,45,72,216,a5f8721dcf4cb9554e4df755ee7cb3a0a4e5d11bc1e12f7c8506fd9e10bdcc94,652478f81ed3d220996f48e23929c5f5f4bfa87f909676970fb70cdb632e07f5,1,SAT,0.798,SAT,1.346,UNKNOWN,64,15.733,SAT,2612,12.009
8,34,2,0,45,72,216,0572b9ce46b9e2e578d48265732b215153d9c4dd1bdba73c66c59a6e6ab972d0,412ae49c0a9d3e3b914f400ee1a51b70cbc7e64215337249b058878b877e3895,1,SAT,0.771,SAT,1.643,UNKNOWN,64,13.691,SAT,1016,4.578
8,34,2,1,45,72,216,0572b9ce46b9e2e578d48265732b215153d9c4dd1bdba73c66c59a6e6ab972d0,303a100e64ec739697fa0ecea6da84604b662eb09d6e7a36fe84d227784fe88f,1,UNSAT,0.704,UNSAT,1.288,UNKNOWN,64,13.045,UNKNOWN,3600,15.972
8,34,2,2,45,72,216,0572b9ce46b9e2e578d48265732b215153d9c4dd1bdba73c66c59a6e6ab972d0,880e7c051da5200b47e44bf46d04031248926eceae58d59e54bee1ec0b76f24c,1,SAT,0.724,SAT,2.641,UNKNOWN,64,13.392,SAT,736,3.779
8,34,3,0,45,72,216,814b3fc85dd2b3287927f0e8844dcef0e925ebf22d7b8f1f6b2b5ab78a328386,a0922888f2e5e8343a7a4bf4cf70b413b43c042e8b65f83161b98db13afc68b1,1,SAT,0.697,SAT,1.351,UNKNOWN,64,13.557,SAT,1173,5.408
8,34,3,1,45,72,216,814b3fc85dd2b3287927f0e8844dcef0e925ebf22d7b8f1f6b2b5ab78a328386,7a9f7b226bd9bce7e1efa6b722338bf1a4693ba3259a2661b899355c4d057ac8,1,SAT,0.677,SAT,1.351,UNKNOWN,64,13.434,SAT,3272,13.882
8,34,3,2,45,72,216,814b3fc85dd2b3287927f0e8844dcef0e925ebf22d7b8f1f6b2b5ab78a328386,704d710853da2cc583b80acb0eb01f8ad3ff52e12db25d8760f5e3dc9ac391d5,1,SAT,0.739,SAT,1.734,UNKNOWN,64,14.197,SAT,1298,5.547
12,51,0,0,66,106,318,07a6062b6f48c5a79a44dcca78ca1f210bf6bd31dc912a7520b39c6871bbd11f,5883e14466a1318b8f2756d6aab78b9ce315d8287ff0b9bb75c54709b45b7267,1,UNSAT,0.854,UNSAT,2.13,UNKNOWN,64,24.381,UNKNOWN,5280,26.191
12,51,0,1,66,106,318,07a6062b6f48c5a79a44dcca78ca1f210bf6bd31dc912a7520b39c6871bbd11f,035365f4c557ffe52d80a1d5efd92aef0c97343753249e4f9383bba474359fb6,1,SAT,0.79,SAT,1.732,UNKNOWN,64,23.512,SAT,933,4.714
12,51,0,2,66,106,318,07a6062b6f48c5a79a44dcca78ca1f210bf6bd31dc912a7520b39c6871bbd11f,8cc42b94a2051a7b23325722ca26c04a516487c35f84369a9c03c06255ce956c,1,SAT,0.752,SAT,1.801,UNKNOWN,64,22.743,SAT,1102,5.94
12,51,1,0,66,106,318,cc05955218ca49b0cab440c38f9a86b3206362cc9e4569b171342d75cbe6faf3,fa629384fd12ec434df0b3d5b0f1ac17a50b2c6b0a4f6977143554d7761428ce,1,SAT,0.748,SAT,1.595,UNKNOWN,64,23.734,SAT,2204,11.196
12,51,1,1,66,106,318,cc05955218ca49b0cab440c38f9a86b3206362cc9e4569b171342d75cbe6faf3,40238cd3e56de768971373f13d2e7708cc2e97670d3f405125b19de7160c6bfc,1,SAT,0.763,SAT,1.729,UNKNOWN,64,22.885,UNKNOWN,5280,26.636
12,51,1,2,66,106,318,cc05955218ca49b0cab440c38f9a86b3206362cc9e4569b171342d75cbe6faf3,4a3eefaaf6e61225af483799c0b0afad0bba47fb3489b966f64ab81fac4ed8a1,1,SAT,0.798,SAT,1.753,UNKNOWN,64,25.015,SAT,4798,23.952
12,51,2,0,66,106,318,ece8b6872beea413847c9bc30bacd5bc945e76dd9e2785a325bba29e898d44ff,10d52d81cc097b921eaaf977ea6c5615c343de12aa980c9f9254a66d3afcd3c5,1,SAT,0.826,SAT,1.733,UNKNOWN,64,26.455,SAT,2510,12.925
12,51,2,1,66,106,318,ece8b6872beea413847c9bc30bacd5bc945e76dd9e2785a325bba29e898d44ff,8a03ae730ecb7d7f436dfb9b4b66036aa14c8dbd691234503ac489480d782ead,1,SAT,0.82,SAT,1.566,UNKNOWN,64,26.666,SAT,1898,10.565
12,51,2,2,66,106,318,ece8b6872beea413847c9bc30bacd5bc945e76dd9e2785a325bba29e898d44ff,5eddc54554fb792f1f579b6b06bcc72eeb63e5dc538314981b5b941e7afc9f86,1,SAT,0.79,SAT,1.671,UNKNOWN,64,22.85,SAT,2406,12.707
12,51,3,0,66,106,318,a2cc059e235f044de0577952688a98fd94e00f65676007c7e88a4c413b18d83e,55775ba291ea45e2ed70e58f812b026e2075de2602a3e7cf5ccdb0e8c528b659,1,SAT,0.754,SAT,1.823,UNKNOWN,64,23.217,UNKNOWN,5280,26.714
12,51,3,1,66,106,318,a2cc059e235f044de0577952688a98fd94e00f65676007c7e88a4c413b18d83e,c26ff0c9ae28fbc316cd4de5058600f44342ebe3b3434fba4a091752f1caa193,1,SAT,0.794,SAT,1.611,UNKNOWN,64,23.045,SAT,1022,5.103
12,51,3,2,66,106,318,a2cc059e235f044de0577952688a98fd94e00f65676007c7e88a4c413b18d83e,bcf4cf3705497d4332dae9629fd9995716cbdab45914f86768f78a151638835e,1,SAT,0.762,SAT,1.644,UNKNOWN,64,24.339,SAT,719,4.127
16,68,0,0,87,140,420,5c5614bcfd0048b8f656aea314c2a7a6db52053bee4eb7b9e427d35c7ceebccb,5314fb6487ad9ae8c0572f3ca6322c5dfe748608426a2eca3f155823956df7c3,1,SAT,0.809,SAT,2.858,UNKNOWN,64,36.04,SAT,1656,10.099
16,68,0,1,87,140,420,5c5614bcfd0048b8f656aea314c2a7a6db52053bee4eb7b9e427d35c7ceebccb,7817dc0671fbfb163a5a2bae661fd5c299cb42d6e1907b9ec33cd2a2a3256e3b,1,UNSAT,0.842,UNSAT,2.021,UNKNOWN,64,35.811,UNKNOWN,6960,38.223
16,68,0,2,87,140,420,5c5614bcfd0048b8f656aea314c2a7a6db52053bee4eb7b9e427d35c7ceebccb,bada1a8523f5ad37e2e94be1e67668040d7d78d1c232a48026020fa6719b977e,1,UNSAT,0.847,UNSAT,2.043,UNKNOWN,64,35.004,UNKNOWN,6960,39.901
16,68,1,0,87,140,420,0d8e6c1584305b53de80d011689c14ac3753a6422043b9e3f4316cd2bf2c50bb,8b74e1d62db769293153d64790dbd44ae3b4033ab034170b95d0b42d451cf237,1,UNSAT,0.883,UNSAT,1.977,UNKNOWN,64,35.88,UNKNOWN,6960,40.651
16,68,1,1,87,140,420,0d8e6c1584305b53de80d011689c14ac3753a6422043b9e3f4316cd2bf2c50bb,6134c25bcdd36dd65fe6371ac8a692a9a67e044b0c20bc4da848435784dc42bd,1,UNSAT,0.82,UNSAT,2.204,UNKNOWN,64,35.117,UNKNOWN,6960,39.635
16,68,1,2,87,140,420,0d8e6c1584305b53de80d011689c14ac3753a6422043b9e3f4316cd2bf2c50bb,07927dbb1ee511761e8053da2f16c140ded8d5213f4829db957d560bec16665c,1,SAT,0.854,SAT,2.142,UNKNOWN,64,35.509,SAT,1476,8.832
16,68,2,0,87,140,420,b1e40d6160941c374ac8af99b018146d6cbead9fbe1a446dc401588ed1b6d006,9b9b58fc5f54f0110cfe4014749357520f48e29301d52d28199811e11677f162,1,SAT,0.793,SAT,2.078,UNKNOWN,64,35.659,SAT,4478,26.339
16,68,2,1,87,140,420,b1e40d6160941c374ac8af99b018146d6cbead9fbe1a446dc401588ed1b6d006,877cf03f48ce756896c4bb946105bb434215afccabc283552cc2643ae99f31cd,1,SAT,0.98,SAT,2.4,UNKNOWN,64,38.433,UNKNOWN,6960,40.321
16,68,2,2,87,140,420,b1e40d6160941c374ac8af99b018146d6cbead9fbe1a446dc401588ed1b6d006,a638bb85141ce3627a13bf80e00cfdc7b6a8f8cfa50d5c1b226ce33ca6713381,1,SAT,1.021,SAT,1.98,UNKNOWN,64,34.774,UNKNOWN,6960,40.44
16,68,3,0,87,140,420,8a760e8bc2274e454c0edbe36ab15983d797375eef367302fe70c493c2f421b9,f9f75e05d740f6fba208f2cc69d66e04c07f5007d129584c4e3e01983b3875ba,1,SAT,0.877,SAT,1.918,UNKNOWN,64,34.819,SAT,1535,8.916
16,68,3,1,87,140,420,8a760e8bc2274e454c0edbe36ab15983d797375eef367302fe70c493c2f421b9,b14c596afb6d87597275cd4099298d5df37f9578b9694e32e526e4da8e95ed12,1,UNSAT,0.793,UNSAT,2.052,UNKNOWN,64,40.406,UNKNOWN,6960,39.602
16,68,3,2,87,140,420,8a760e8bc2274e454c0edbe36ab15983d797375eef367302fe70c493c2f421b9,561368b85a55576bc2263e76e53aff0254b54dd4240e859f74bc20e4c6c08829,1,SAT,0.905,SAT,2.07,UNKNOWN,64,34.211,UNKNOWN,6960,38.422
24,102,0,0,129,208,624,25243a36a69004b98825e90c3019047c4e8e74bad56d1546af97e633b375d674,0075fef7dbc8ddb864e8d44cfba64fe868c8ddbd1ba7f98c1c4018739ab15cba,1,SAT,0.962,SAT,3.492,UNKNOWN,64,71.167,UNKNOWN,10320,73.247
24,102,0,1,129,208,624,25243a36a69004b98825e90c3019047c4e8e74bad56d1546af97e633b375d674,2538e93cea2a9a00b1afb1d31a3f51901cd64d7ba52ae5a042a1baf32572553d,1,SAT,1.092,SAT,3.212,UNKNOWN,64,67.669,UNKNOWN,10320,77.335
24,102,0,2,129,208,624,25243a36a69004b98825e90c3019047c4e8e74bad56d1546af97e633b375d674,738a503c00c0551235cfc655435bef1d5c16a7d60528f55ae910e88e4b24e537,1,SAT,0.975,SAT,2.937,UNKNOWN,64,77.37,UNKNOWN,10320,74.183
24,102,1,0,129,208,624,628bd20d4a370211de9b41e3f1d03723e1c6f5423cbf5d66570e936876e35ba8,953631a54d1bf31d7913405e981bd176c3f45f558a816ad43374ffa75debd834,1,UNSAT,1.007,UNSAT,3.013,UNKNOWN,64,69.471,UNKNOWN,10320,74.609
24,102,1,1,129,208,624,628bd20d4a370211de9b41e3f1d03723e1c6f5423cbf5d66570e936876e35ba8,e5e1d4fe2879feeea4535210096b7aab45e5b77a01c68285aabcb27aa5998f2d,1,SAT,0.987,SAT,2.835,UNKNOWN,64,69.513,SAT,6979,51.522
24,102,1,2,129,208,624,628bd20d4a370211de9b41e3f1d03723e1c6f5423cbf5d66570e936876e35ba8,0c686fee7a1075250e8bf4470e8f967933f6b332585b596ca7a69459fd24b6c5,1,SAT,0.975,SAT,2.745,UNKNOWN,64,67.041,SAT,9438,67.898
24,102,2,0,129,208,624,b47c462b5dcf3c90125f83c3d29f36668dbe201bf1f7c1120c83792ed418957f,771f40f3d3a9d76a4d90adacd0d12027f915df003374846923b8b8325cec08c4,1,SAT,1.012,SAT,2.862,UNKNOWN,64,69.825,SAT,4272,30.651
24,102,2,1,129,208,624,b47c462b5dcf3c90125f83c3d29f36668dbe201bf1f7c1120c83792ed418957f,5a891722f86066cc0aa65198c09d31c5475e7b5a9be8394bef106569a9d457c2,1,UNSAT,0.996,UNSAT,3.07,UNKNOWN,64,67.447,UNKNOWN,10320,72.09
24,102,2,2,129,208,624,b47c462b5dcf3c90125f83c3d29f36668dbe201bf1f7c1120c83792ed418957f,fbad11123caefaca04ab9edc7b7aa17cf7423d8fb46fa6e4788a87073d3e0ae6,1,SAT,0.99,SAT,2.85,UNKNOWN,64,66.696,UNKNOWN,10320,73.654
24,102,3,0,129,208,624,749ac6dbc2bb47f0277386bc53a62809c2db7861ca975e01f9a57cbf44f6f599,6c866cf7219eee2436ccf2e2aafa96a12f501f134d8809dfda5c789945ad1597,1,SAT,1.017,SAT,2.837,UNKNOWN,64,66.616,SAT,4039,29.134
24,102,3,1,129,208,624,749ac6dbc2bb47f0277386bc53a62809c2db7861ca975e01f9a57cbf44f6f599,1e45febe4e3eade95b648fccba17c47244f50ff171214b843e18f9ea69f0d2c6,1,SAT,0.938,SAT,2.835,UNKNOWN,64,66.974,UNKNOWN,10320,73.41
24,102,3,2,129,208,624,749ac6dbc2bb47f0277386bc53a62809c2db7861ca975e01f9a57cbf44f6f599,907b7ac85ed14c6f3444d48cc04316855f5608e1b69b3639463b4153f74520fa,1,SAT,0.995,SAT,2.91,UNKNOWN,64,67.444,SAT,6163,43.584
32,136,0,0,171,276,828,b6d620c844401d1c1d514aac6f1f5ed38744352f9838315358f2ef7a7a82e54c,7cf2feebf8b08732a0a6113759ce05aa6f4b70ec95f290d6528751d7d72bee76,1,UNSAT,1.181,UNSAT,3.897,UNKNOWN,64,119.924,UNKNOWN,13680,117.072
32,136,0,1,171,276,828,b6d620c844401d1c1d514aac6f1f5ed38744352f9838315358f2ef7a7a82e54c,f98eb63cb98c25660dbca220bebb32715ee83439cd0e0f6c69bbee1734b17e55,1,SAT,1.075,SAT,3.479,UNKNOWN,64,117.975,UNKNOWN,13680,119.584
32,136,0,2,171,276,828,b6d620c844401d1c1d514aac6f1f5ed38744352f9838315358f2ef7a7a82e54c,ff2736023f32c697ffcc8e9a88c47bee70ebf72a1a21decd109edd78043ed8cb,1,SAT,1.081,SAT,3.823,UNKNOWN,64,136.979,SAT,6714,59.07
32,136,1,0,171,276,828,6fdb38620787a498f6c8c210a93ebb57c1c6f69d62ee643ad4398034a53abe0b,a3a174c21310dd4cf878794591e855b3f3ff59e1a67990598f2a4cee93a71df8,1,SAT,1.22,SAT,3.981,UNKNOWN,64,120.789,UNKNOWN,13680,135.023
32,136,1,1,171,276,828,6fdb38620787a498f6c8c210a93ebb57c1c6f69d62ee643ad4398034a53abe0b,e5a82ec454d7b5eded70c6956831e7eb1431bd034ca8405e79bf73bc59ae47d4,1,UNSAT,1.118,UNSAT,3.793,UNKNOWN,64,127.462,UNKNOWN,13680,119.623
32,136,1,2,171,276,828,6fdb38620787a498f6c8c210a93ebb57c1c6f69d62ee643ad4398034a53abe0b,79f7fbd6c3f78115f5698c5e216338e78f176bdbc2ee2011e810bf82b1280dcf,1,UNSAT,1.144,UNSAT,3.731,UNKNOWN,64,123.04,UNKNOWN,13680,119.16
32,136,2,0,171,276,828,c17d67f25413bebde89069d064b741028a93030dbc8fe988030ade9e9c19e0bd,7cdd4f6d7e611f470c65f437b5df25cc2c2ca0f3f43065480435c0fb0086e268,1,UNSAT,1.128,UNSAT,3.743,UNKNOWN,64,119.245,UNKNOWN,13680,121.719
32,136,2,1,171,276,828,c17d67f25413bebde89069d064b741028a93030dbc8fe988030ade9e9c19e0bd,744f4da31797e8d5b5870499334385ed094d02b6d78a1773531717b63b8d7873,1,SAT,1.089,SAT,3.525,UNKNOWN,64,128.148,UNKNOWN,13680,121.487
32,136,2,2,171,276,828,c17d67f25413bebde89069d064b741028a93030dbc8fe988030ade9e9c19e0bd,f8be00ddbf0b49af21fca49098a30ddd4f18a316a5a44084a3fd50edf256c20d,1,SAT,1.401,SAT,3.699,UNKNOWN,64,127.336,UNKNOWN,13680,126.457
32,136,3,0,171,276,828,62420a4d8ed9d01944b5b263b0d2e4b1e091f715bd7dc3ed70675d0429603cb3,dc66cae2929cc3536ff28c521c98e6d9a842850fae0e61e0ef28a82788b70754,1,UNSAT,1.275,UNSAT,4.823,UNKNOWN,64,144.024,UNKNOWN,13680,123.843
32,136,3,1,171,276,828,62420a4d8ed9d01944b5b263b0d2e4b1e091f715bd7dc3ed70675d0429603cb3,a62d22297c9f0c0d46f62e2ad737892de3d30fbe1227e2d398b9ba87719e3d14,1,SAT,1.265,SAT,3.986,UNKNOWN,64,128.18,UNKNOWN,13680,126.33
32,136,3,2,171,276,828,62420a4d8ed9d01944b5b263b0d2e4b1e091f715bd7dc3ed70675d0429603cb3,7ea46dfb1d9c2e19f6ecaf9bf42920e37f10e267aba171bd62aa26fa553057fe,1,SAT,1.12,SAT,3.711,UNKNOWN,64,127.921,SAT,9842,90.681
```

</details>

<details><summary>paired.csv</summary>

```text
n,shape,sign,truth,direct,direct_flips,eliminate,eliminate_flips
8,0,0,SAT,SAT,609,SAT,6
8,0,1,SAT,SAT,678,SAT,2
8,0,2,SAT,SAT,1122,SAT,4
8,1,0,SAT,UNKNOWN,3600,SAT,16
8,1,1,SAT,SAT,268,SAT,6
8,1,2,SAT,SAT,2431,SAT,2
8,2,0,SAT,SAT,1745,SAT,5
8,2,1,UNSAT,UNKNOWN,3600,UNKNOWN,3600
8,2,2,SAT,SAT,310,SAT,2
8,3,0,SAT,SAT,1172,SAT,18
8,3,1,SAT,UNKNOWN,3600,SAT,159
8,3,2,SAT,SAT,726,SAT,40
12,0,0,UNSAT,UNKNOWN,5280,UNKNOWN,5280
12,0,1,SAT,SAT,1945,SAT,32
12,0,2,SAT,SAT,2420,SAT,8
12,1,0,SAT,SAT,999,SAT,26
12,1,1,SAT,UNKNOWN,5280,SAT,13
12,1,2,SAT,SAT,1515,SAT,33
12,2,0,SAT,SAT,769,SAT,3
12,2,1,SAT,SAT,718,SAT,29
12,2,2,SAT,SAT,5190,SAT,177
12,3,0,SAT,SAT,3811,SAT,11
12,3,1,SAT,SAT,876,SAT,8
12,3,2,SAT,SAT,1301,SAT,5
16,0,0,SAT,UNKNOWN,6960,SAT,117
16,0,1,UNSAT,UNKNOWN,6960,UNKNOWN,6960
16,0,2,UNSAT,UNKNOWN,6960,UNKNOWN,6960
16,1,0,UNSAT,UNKNOWN,6960,UNKNOWN,6960
16,1,1,UNSAT,UNKNOWN,6960,UNKNOWN,6960
16,1,2,SAT,SAT,4158,SAT,15
16,2,0,SAT,SAT,3265,SAT,21
16,2,1,SAT,UNKNOWN,6960,SAT,31
16,2,2,SAT,UNKNOWN,6960,SAT,55
16,3,0,SAT,SAT,4753,SAT,21
16,3,1,UNSAT,UNKNOWN,6960,UNKNOWN,6960
16,3,2,SAT,UNKNOWN,6960,SAT,201
24,0,0,SAT,UNKNOWN,10320,SAT,89
24,0,1,SAT,SAT,4871,SAT,17
24,0,2,SAT,UNKNOWN,10320,SAT,18
24,1,0,UNSAT,UNKNOWN,10320,UNKNOWN,10320
24,1,1,SAT,UNKNOWN,10320,SAT,20
24,1,2,SAT,SAT,7137,SAT,35
24,2,0,SAT,SAT,4995,SAT,246
24,2,1,UNSAT,UNKNOWN,10320,UNKNOWN,10320
24,2,2,SAT,UNKNOWN,10320,SAT,227
24,3,0,SAT,SAT,7507,SAT,21
24,3,1,SAT,UNKNOWN,10320,SAT,23
24,3,2,SAT,UNKNOWN,10320,SAT,143
32,0,0,UNSAT,UNKNOWN,13680,UNKNOWN,13680
32,0,1,SAT,UNKNOWN,13680,SAT,73
32,0,2,SAT,UNKNOWN,13680,SAT,1029
32,1,0,SAT,SAT,4804,SAT,18
32,1,1,UNSAT,UNKNOWN,13680,UNKNOWN,13680
32,1,2,UNSAT,UNKNOWN,13680,UNKNOWN,13680
32,2,0,UNSAT,UNKNOWN,13680,UNKNOWN,13680
32,2,1,SAT,SAT,6023,SAT,41
32,2,2,SAT,SAT,6032,SAT,414
32,3,0,UNSAT,UNKNOWN,13680,UNKNOWN,13680
32,3,1,SAT,UNKNOWN,13680,SAT,111
32,3,2,SAT,SAT,5916,SAT,21
```

</details>

<details><summary>holdout.csv</summary>

```text
n,m,shape,sign,npsi,mpsi,pairs,affine_shape,phi_sha256,initial_conflicts,truth,phi_ms,sc_reference,sc_ms,direct_ms,direct,direct_flips,eliminate_ms,eliminate,eliminate_flips
64,273,0,0,340,550,1650,9830e68219e124751286f2c4c16457bbae3ff1b56da84c79ab6e51bd0a4e68a2,1a29f993fe82f0447f481d63d6bc80298325c016b9e41be83ca431069021cbce,1,UNSAT,3.963,UNSAT,12.725,402.114,UNKNOWN,27200,118.155,UNKNOWN,27200
64,273,0,1,340,550,1650,9830e68219e124751286f2c4c16457bbae3ff1b56da84c79ab6e51bd0a4e68a2,ef376bc52603908700c71d79529e5193b07c739e5456e04cec6a5e7370995f62,1,SAT,1.881,SAT,8.474,399.336,UNKNOWN,27200,63.592,SAT,15140
64,273,0,2,340,550,1650,9830e68219e124751286f2c4c16457bbae3ff1b56da84c79ab6e51bd0a4e68a2,894350f04f6150bc7dc13044b6f6a03b4b01d9bd070886a5cc6d125bc7fcdd22,1,SAT,1.671,SAT,7.989,408.74,UNKNOWN,27200,1.376,SAT,236
64,273,1,0,340,550,1650,9a876b7bd68570f406c3629506e5e2b8a18272360a9169a1a0739706926c599d,b9d8245a292e3d8dce88c4812c72f0db6c36ef52790b9aaa1418e3bb0ced9487,1,UNSAT,1.714,UNSAT,11.296,408.679,UNKNOWN,27200,118.688,UNKNOWN,27200
64,273,1,1,340,550,1650,9a876b7bd68570f406c3629506e5e2b8a18272360a9169a1a0739706926c599d,610728166af1c906f299a00623cb1f2dcb4a70ccc99931f7591c248ce0c61a9b,1,UNSAT,1.821,UNSAT,8.2,399.909,UNKNOWN,27200,118.844,UNKNOWN,27200
64,273,1,2,340,550,1650,9a876b7bd68570f406c3629506e5e2b8a18272360a9169a1a0739706926c599d,3c4028a4bf4ace722a8bbcc09045d4c84793ef97a76a6a2305778fb369a78ce9,1,UNSAT,2.005,UNSAT,8.655,407.513,UNKNOWN,27200,117.453,UNKNOWN,27200
96,409,0,0,508,822,2466,04ef3aa48e7288ca8ec0b72fca770bcefec1cc47d5d587a210a04dc73f13be28,f6121fdfcd88dfe44119a23e627cfaf70fd13c7e9d24c47919c22bbb2caafa39,1,SAT,3.408,SAT,13.052,872.374,UNKNOWN,40640,61.446,SAT,13864
96,409,0,1,508,822,2466,04ef3aa48e7288ca8ec0b72fca770bcefec1cc47d5d587a210a04dc73f13be28,97fb6326dcefe929a62e976bb74da035def5053040c680a842a3a6c11fbf4e34,1,UNSAT,5.846,UNSAT,40.041,886.299,UNKNOWN,40640,187.09,UNKNOWN,40640
96,409,0,2,508,822,2466,04ef3aa48e7288ca8ec0b72fca770bcefec1cc47d5d587a210a04dc73f13be28,c6188daefc3528c6b1c2679cafbb7fe92d5e40e62b72ad85f550ba1f5b25ee75,1,SAT,2.798,SAT,10.232,859.379,UNKNOWN,40640,2.144,SAT,401
96,409,1,0,508,822,2466,3768a4f44746e191f6ac41b5d23fc281507aff04e3ab283bbb9388c947e9523e,45e442f417ae2c8fb6c5411cb6e34fe4ccf14ca2c9916477f6d34ab0efee88af,1,UNSAT,5.119,UNSAT,24.195,862.486,UNKNOWN,40640,180.338,UNKNOWN,40640
96,409,1,1,508,822,2466,3768a4f44746e191f6ac41b5d23fc281507aff04e3ab283bbb9388c947e9523e,4e4bd19ff5f35235fc08c9f15044242d014c38e388b79f71ae58dec319e5d1f7,1,SAT,2.191,SAT,11.904,871.256,UNKNOWN,40640,2.888,SAT,568
96,409,1,2,508,822,2466,3768a4f44746e191f6ac41b5d23fc281507aff04e3ab283bbb9388c947e9523e,8a148d352bd29932ef08149eb1ac118a4f9ecd9555a0df62d9a87beeda8de16f,1,SAT,4.726,SAT,11.974,937.637,UNKNOWN,40640,2.189,SAT,396
128,545,0,0,676,1094,3282,9ca409418e93759512ca9028fa76f39f88d520d7b3bb5c3535e6056b5e40542f,9b9a988213be69e4d7184502b6ef391433b343658c5ac4a98871bb2bf9d1f493,1,SAT,6.526,SAT,41.144,1565.023,UNKNOWN,54080,7.837,SAT,1574
128,545,0,1,676,1094,3282,9ca409418e93759512ca9028fa76f39f88d520d7b3bb5c3535e6056b5e40542f,0a19f7fcb16c077d1a7079a865ec4a10b4fd60c5df1b149f06bf08fb6cb02020,1,UNSAT,14.347,UNSAT,58.339,1640.282,UNKNOWN,54080,282.557,UNKNOWN,54080
128,545,0,2,676,1094,3282,9ca409418e93759512ca9028fa76f39f88d520d7b3bb5c3535e6056b5e40542f,f74e0c6a40ebb50f17420eac6f2423c8ce878fecf3c9923187f18e0d294994bb,1,SAT,12.181,SAT,46.579,1614.564,UNKNOWN,54080,245.107,UNKNOWN,54080
128,545,1,0,676,1094,3282,7cfdb1f800c8e3741db5b3aa7dceca8a62aa868d4e3e58c9accb4a0e8d4f9406,eba52ce8640cba5c8943431029d0744dabc337944374d4e8265d55c20b3b8d23,1,SAT,9.76,SAT,17.626,1565.903,UNKNOWN,54080,3.88,SAT,637
128,545,1,1,676,1094,3282,7cfdb1f800c8e3741db5b3aa7dceca8a62aa868d4e3e58c9accb4a0e8d4f9406,4f747b94e83d9321bb4adf1a80f4d13ed7d6907ac47e329d10db9a9204f3178c,1,UNSAT,11.14,UNSAT,33.9,1541.952,UNKNOWN,54080,261.412,UNKNOWN,54080
128,545,1,2,676,1094,3282,7cfdb1f800c8e3741db5b3aa7dceca8a62aa868d4e3e58c9accb4a0e8d4f9406,bf2c43901689900a685f7f97d1b6d5ef3c5f0edc278dd5045a3618da0cea99c5,1,UNSAT,14.547,UNSAT,60.251,1546.691,UNKNOWN,54080,248.268,UNKNOWN,54080
```

</details>

<details><summary>plan.txt</summary>

```text
Before any benchmark measurements. Random unsigned triples: each clause samples 3 distinct variables, uniformly, ordered; unsigned triples can recur. Signs: iid, no rejection of duplicates. Five n=[8,12,16,24,32], m=(426*n+50)//100, shape j=0..3, replicate k=0..2; incidence seed 16069000+1000*n+j, sign 26069000+1000*n+10*j+k. Exact PR57 switch psi and 3 blocker/selector pairs per clause. Same coefficients across signs within each shape. Initial red all zero and choose first true literal, else slot 0, count intersections exactly one. No dropped/replaced formula. Exact solve-two-axis.py capped at 64 opened nodes (limit hit => UNKNOWN unless exhausted; no memo or changed branching). Polynomial-budget candidate on psi selects blue to minimize conflicts for current red, chooses uniform violated clause and flips one of its 3 red variables (prob 1/2 uniform, otherwise minimum change in total false clauses, ties random); four attempts total, first all zero then three independent random starts; 20*npsi flips per attempt; PRNG 36069000+1000*n+10*j+k. No negative verdict from bounded heuristic. Recheck true witnesses on psi and paired SC constraints. Z3 independently solves phi and compact SC(psi) each, 5s timeout per call. Report solved/censored by n, SAT/UNSAT, effort and pairing, no fit. Solver time excludes instance generation. No population-level inference.
```

</details>

<details><summary>bench/run.py</summary>

```python
"""Standard-library driver; libz3 and sibling source files listed in the report."""
from pathlib import Path
import ctypes as C
from ctypes.util import find_library
import itertools, runpy, random, json, hashlib, csv, time, sys, re
from collections import defaultdict
HERE=Path(__file__).resolve().parent
solver=HERE.parent/'solve-two-axis.py'
pr=runpy.run_path(str(HERE.parent/'pr57-Kernel-R-increment-08-repair-check.py'))
code=solver.read_text()
assert code.count('        nodes += 1')==1
ns={}
exec(code.replace('        nodes += 1','        if nodes == 64:\n            return "limit",nodes\n        nodes += 1'),ns)
solve=ns['solve']
lib=C.CDLL(find_library('z3')); ptr=C.c_void_p; st=C.c_char_p
def bind(name,ret,*args):
    f=getattr(lib,'Z3_'+name); f.restype=ret; f.argtypes=list(args);return f
mkcfg=bind('mk_config',ptr);delcfg=bind('del_config',None,ptr)
mkctx=bind('mk_context',ptr,ptr);delctx=bind('del_context',None,ptr)
mksol=bind('mk_solver',ptr,ptr);solinc=bind('solver_inc_ref',None,ptr,ptr);soldec=bind('solver_dec_ref',None,ptr,ptr)
read=bind('solver_from_string',None,ptr,ptr,st);check=bind('solver_check',C.c_int,ptr,ptr)
model=bind('solver_get_model',ptr,ptr,ptr);mi=bind('model_inc_ref',None,ptr,ptr);md=bind('model_dec_ref',None,ptr,ptr)
sy=bind('mk_string_symbol',ptr,ptr,st);bs=bind('mk_bool_sort',ptr,ptr);mk=bind('mk_const',ptr,ptr,ptr,ptr)
me=bind('model_eval',C.c_bool,ptr,ptr,ptr,C.c_bool,C.POINTER(ptr));bv=bind('get_bool_value',C.c_int,ptr,ptr)
mp=bind('mk_params',ptr,ptr);pi=bind('params_inc_ref',None,ptr,ptr);pd=bind('params_dec_ref',None,ptr,ptr)
pu=bind('params_set_uint',None,ptr,ptr,ptr,C.c_uint);attach=bind('solver_set_params',None,ptr,ptr,ptr)
ver=bind('get_full_version',st)().decode()
def z3run(names, constraints):
    cfg=mkcfg();ctx=mkctx(cfg);delcfg(cfg);sol=mksol(ctx);solinc(ctx,sol)
    params=mp(ctx);pi(ctx,params);pu(ctx,params,sy(ctx,b'timeout'),5000);attach(ctx,sol,params);pd(ctx,params)
    smt='\n'.join([f'(declare-const {x} Bool)' for x in names]+[f'(assert {t})' for t in constraints]).encode()
    t=time.perf_counter();read(ctx,sol,smt);status=check(ctx,sol);ms=1000*(time.perf_counter()-t)
    vals={}
    if status==1:
        mod=model(ctx,sol);mi(ctx,mod);sort=bs(ctx)
        for x in names:
            out=ptr();assert me(ctx,mod,mk(ctx,sy(ctx,x.encode()),sort),True,C.byref(out))
            vals[x]=bv(ctx,out)==1
        md(ctx,mod)
    soldec(ctx,sol);delctx(ctx)
    return {1:'SAT',-1:'UNSAT',0:'UNKNOWN'}[status],round(ms,3),vals
def literal(l): return f'x{l}' if l>0 else f'(not x{-l})'
def clauses_ok(cs,x):return all(any(x[abs(l)-1]==(l>0) for l in row) for row in cs)
def prep(cs):
    pairs=[];constraints=[]; bn=[]
    for j,row in enumerate(cs):
        b1,b2=f'b{2*j}',f'b{2*j+1}';bn.extend((b1,b2))
        left,right=1<<(2*j+1),1<<(2*j+2)
        for l,b,y in zip(row,(left,right,1^left^right),(b1,b2,f'(= {b1} {b2})')):
            pairs.append(((1<<abs(l))^int(l>0),b))
            constraints.append(f'(=> {y} {literal(l)})')
    return pairs,constraints,bn
def select(cs,x):
    bits=0;bad=0
    for j,row in enumerate(cs):
        choice=next((k for k,l in enumerate(row) if x[abs(l)-1]==(l>0)),None)
        if choice is None:choice=0;bad+=1
        if choice<2:bits |= 1<<(2*j+choice+1)
    return bits,bad
def vmask(x):return sum(int(t)<<(i+1) for i,t in enumerate(x))
def witness(pairs,rx,by):
    return all(not(((1|rx)&r).bit_count()%2 and ((1|by)&b).bit_count()%2) for r,b in pairs)
def heuristic(cs,n,rng):
    occ=[[] for _ in range(n)]
    for j,row in enumerate(cs):
        for l in row:occ[abs(l)-1].append((j,l>0))
    total=0
    for a in range(4):
        x=[0]*n if a==0 else [rng.randrange(2) for _ in range(n)]
        counts=[sum(x[abs(l)-1]==(l>0) for l in row) for row in cs]
        bad={j for j,c in enumerate(counts) if c==0}
        for step in range(20*n+1):
            if not bad:return x,total
            if step==20*n:break
            row=cs[rng.choice(sorted(bad))];candidates=[abs(l)-1 for l in row]
            if rng.randrange(2):
                def loss(v):
                    return sum((c==1) if x[v]==p else -(c==0) for j,p in occ[v] for c in [counts[j]])
                losses=list(map(loss,candidates));candidates=[v for v,l in zip(candidates,losses) if l==min(losses)]
            v=rng.choice(candidates)
            for j,p in occ[v]:
                counts[j]+= -1 if x[v]==p else 1
                if counts[j]:bad.discard(j)
                else:bad.add(j)
            x[v]^=1; total+=1
    return None,total
def one(n,j,k):
    m=(426*n+50)//100
    shape=random.Random(16069000+1000*n+j)
    rng=random.Random(26069000+1000*n+10*j+k)
    phi=[tuple(v if rng.randrange(2) else -v for v in shape.sample(range(1,n+1),3)) for _ in range(m)]
    psi,n2=pr['switch'](phi,n); pairs,cons,bn=prep(psi)
    names=[f'x{i}' for i in range(1,n2+1)]
    y0,c0=select(psi,[0]*n2)
    assert c0==1 and sum(bool(r&1) and ((1|y0)&b).bit_count()%2 for r,b in pairs)==1
    st,ms,z=z3run(names[:n],['(or '+' '.join(map(literal,row))+')' for row in phi])
    if st=='SAT':assert clauses_ok(phi,[z[v] for v in names[:n]])
    sr,mr,z=z3run(names+bn,cons)
    if sr=='SAT':
        rx=vmask([z[v] for v in names]); by=vmask([z[v] for v in bn])
        assert witness(pairs,rx,by) and clauses_ok(psi,[z[v] for v in names])
    assert 'UNKNOWN' in (st,sr) or st==sr
    if n<=12:
        brute=any(clauses_ok(phi,x) for x in itertools.product((0,1),repeat=n))
        assert ('SAT' if brute else 'UNSAT')==st
    t=time.perf_counter()
    x,flips=heuristic(psi,n2,random.Random(36069000+1000*n+10*j+k))
    mh=round((time.perf_counter()-t)*1000,3)
    if x is not None:
        yy,bad=select(psi,x);assert not bad and witness(pairs,vmask(x),yy) and clauses_ok(phi,x[:n]) and st!='UNSAT'
    t=time.perf_counter();ans,nodes=solve(pairs,n2,len(bn));me=round((time.perf_counter()-t)*1000,3)
    exact='UNKNOWN' if ans=='limit' else ('UNSAT' if ans is None else 'SAT')
    if exact=='SAT':assert witness(pairs,*ans)
    assert exact=='UNKNOWN' or st in ('UNKNOWN',exact)
    enc=lambda vals:hashlib.sha256(json.dumps(vals,separators=(',',':')).encode()).hexdigest()
    return dict(n=n,m=m,shape=j,sign=k,npsi=n2,mpsi=len(psi),pairs=len(pairs),affine_shape=enc([(r>>1,b>>1) for r,b in pairs]),phi_sha256=enc(phi),initial_conflicts=c0,phi_reference=st,phi_ms=ms,sc_reference=sr,sc_ms=mr,exact=exact,nodes=nodes,exact_ms=me,repair='SAT' if x is not None else 'UNKNOWN',flips=flips,repair_ms=mh)
if __name__=='__main__':
    out=HERE/'results.csv'
    with out.open('w') as f:
        writer=None
        for n in (8,12,16,24,32):
            for j in range(4):
                sh=None
                for k in range(3):
                    r=one(n,j,k)
                    assert sh is None or sh==r['affine_shape']
                    sh=r['affine_shape']
                    if writer is None:writer=csv.DictWriter(f,fieldnames=r);writer.writeheader()
                    writer.writerow(r);f.flush()
            print(n,'complete',ver,flush=True)
```

</details>

<details><summary>bench/paired.py</summary>

```python
"""Exploratory paired followup after primary results; all 60, no replacements."""
from pathlib import Path
import runpy, random, json, hashlib, csv
from collections import Counter
here=Path(__file__).parent
d=runpy.run_path(str(here/'run.py'))
source=(here/'run.py').read_text()
fn=source[source.index('def heuristic('):source.index('def one(')]
fn=fn.replace('def heuristic(cs,n,rng):','def heuristic(cs,n,rng,budget):').replace('20*n','budget')
scope={};exec(fn,scope);walk=scope['heuristic']
def val(l,x):return x[abs(l)-1]==int(l>0)
rows=list(csv.DictReader((here/'results.csv').open()))
out=[]
for row in rows:
    n,m,j,k=(int(row[key]) for key in ('n','m','shape','sign'))
    shape=random.Random(16069000+1000*n+j);sign=random.Random(26069000+1000*n+10*j+k)
    phi=[tuple(v if sign.randrange(2) else -v for v in shape.sample(range(1,n+1),3)) for _ in range(m)]
    assert hashlib.sha256(json.dumps(phi,separators=(',',':')).encode()).hexdigest()==row['phi_sha256']
    psi,N=d['pr']['switch'](phi,n); pairs,_,_=d['prep'](psi)
    recovered=[(psi[2*i][1],psi[2*i+1][1],psi[2*i+1][2]) for i in range(m)]
    assert recovered==phi
    # Same seed across signs as well as arms; effort cap from psi for both arms.
    seed=46069000+1000*n+j
    stats={}
    for name,F,nn in [('direct',psi,N),('eliminate',recovered,n)]:
        x,flips=walk(F,nn,random.Random(seed),20*N)
        if x is not None:
            if name=='eliminate':
                x=x+[1,0,0]+[int(not val(c[0],x)) for c in recovered]
            blue,bad=d['select'](psi,x)
            assert not bad and row['phi_reference']=='SAT'
            assert d['clauses_ok'](psi,x) and d['witness'](pairs,d['vmask'](x),blue)
        stats[name]='SAT' if x is not None else 'UNKNOWN';stats[name+'_flips']=flips
    out.append(dict(n=n,shape=j,sign=k,truth=row['phi_reference'],**stats))
with (here/'paired.csv').open('w') as f:
    w=csv.DictWriter(f,fieldnames=out[0]);w.writeheader();w.writerows(out)
for n in (8,12,16,24,32):
    print(n,Counter((r['direct'],r['eliminate']) for r in out if r['n']==n and r['truth']=='SAT'))
print('all',Counter((r['direct'],r['eliminate']) for r in out if r['truth']=='SAT'))
```

</details>

<details><summary>bench/holdout.py</summary>

```python
"""Fresh sizes after the paired comparison. Two shapes, three sign draws per size.
All four seed namespaces shift by 10 million. Same fold, budgets and reference.
"""
from pathlib import Path
import runpy,random,csv,time,hashlib,json
here=Path(__file__).parent
d=runpy.run_path(str(here/'run.py'))
src=(here/'run.py').read_text()
fn=src[src.index('def heuristic('):src.index('def one(')].replace('def heuristic(cs,n,rng):','def heuristic(cs,n,rng,budget):').replace('20*n','budget')
scope={};exec(fn,scope);walk=scope['heuristic']
def val(l,x):return x[abs(l)-1]==int(l>0)
def measure(n,j,k):
    m=(426*n+50)//100
    sh=random.Random(56069000+1000*n+j);sg=random.Random(66069000+1000*n+10*j+k)
    phi=[tuple(v if sg.randrange(2) else -v for v in sh.sample(range(1,n+1),3)) for _ in range(m)]
    psi,N=d['pr']['switch'](phi,n); pairs,cons,bn=d['prep'](psi)
    recovered=[(psi[2*i][1],psi[2*i+1][1],psi[2*i+1][2]) for i in range(m)]
    assert recovered==phi
    blue0,bad0=d['select'](psi,[0]*N)
    assert bad0==1 and sum(bool(r&1) and ((1|blue0)&b).bit_count()%2 for r,b in pairs)==1
    names=[f'x{i}' for i in range(1,N+1)]
    st,ms,z=d['z3run'](names[:n],['(or '+' '.join(map(d['literal'],row))+')' for row in phi])
    if st=='SAT':assert d['clauses_ok'](phi,[z[v] for v in names[:n]])
    sr,mr,z=d['z3run'](names+bn,cons)
    if sr=='SAT':
        assert d['witness'](pairs,d['vmask']([z[v] for v in names]),d['vmask']([z[v] for v in bn]))
    assert 'UNKNOWN' in (st,sr) or st==sr
    out=dict(n=n,m=m,shape=j,sign=k,npsi=N,mpsi=len(psi),pairs=len(pairs),affine_shape=hashlib.sha256(json.dumps([(r>>1,b>>1) for r,b in pairs],separators=(',',':')).encode()).hexdigest(),phi_sha256=hashlib.sha256(json.dumps(phi,separators=(',',':')).encode()).hexdigest(),initial_conflicts=bad0,truth=st,phi_ms=ms,sc_reference=sr,sc_ms=mr)
    for name,F,nn in [('direct',psi,N),('eliminate',recovered,n)]:
        seed=76069000+1000*n+j
        t=time.perf_counter();x,flips=walk(F,nn,random.Random(seed),20*N)
        out[name+'_ms']=round(1000*(time.perf_counter()-t),3)
        if x is not None:
            if name=='eliminate':x=x+[1,0,0]+[int(not val(c[0],x)) for c in recovered]
            blue,bad=d['select'](psi,x)
            assert not bad and out['truth']!='UNSAT' and sr!='UNSAT'
            assert d['clauses_ok'](psi,x) and d['witness'](pairs,d['vmask'](x),blue)
        out[name]='SAT' if x is not None else 'UNKNOWN';out[name+'_flips']=flips
    return out
if __name__=='__main__':
    with (here/'holdout.csv').open('w') as f:
        writer=None
        for n in (64,96,128):
            for j in range(2):
                sh=None
                for k in range(3):
                    r=measure(n,j,k)
                    assert sh is None or sh==r['affine_shape']
                    sh=r['affine_shape']
                    if writer is None:writer=csv.DictWriter(f,fieldnames=r);writer.writeheader()
                    writer.writerow(r);f.flush()
            print(n,'holdout complete',flush=True)
```

</details>

<details><summary>solve-two-axis.py</summary>

```python
"""Binary two-axis feasibility after independent linear parametrization.
A mask encodes c + sum_i a_i x_i: bit 0 is c, bit i>=1 is a_i.
"""
def affine_value(form, parameters):
    return ((form & (1 | parameters)).bit_count() & 1)

def linear_solution(rows):
    basis = {}
    for value, rhs in rows:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value, rhs
                break
            v, b = basis[pivot]
            value, rhs = value ^ v, rhs ^ b
        else:
            if rhs:
                return None
    answer = 0
    for pivot in sorted(basis):
        row, rhs = basis[pivot]
        if (row & answer).bit_count() % 2 != rhs:
            answer |= 1 << pivot
    return answer

def tensor(red, blue, width):
    out = 0
    while red:
        lowest = red & -red
        out ^= blue << ((lowest.bit_length() - 1)*width)
        red ^= lowest
    return out

def solve(pairs, nred, nblue):
    pairs = tuple(pairs)
    rmap = [1 << i for i in range(1,nred+1)]
    bmap = [1 << i for i in range(1,nblue+1)]
    stack = [(pairs,rmap,bmap)]
    nodes = 0
    width = nblue + 1
    while stack:
        equations, rm, bm = stack.pop()
        nodes += 1
        lifted = [(1,1)] + [(tensor(r,b,width),0) for r,b in equations]
        matrix = linear_solution(lifted)
        if matrix is None:
            continue
        x = sum(((matrix >> (i*width)) & 1) << i for i in range(1,nred+1))
        y = matrix & ((1<<width)-2)
        conflict = next(((r,b) for r,b in equations if
                         affine_value(r,x) and affine_value(b,y)), None)
        if conflict is None:
            rx = sum(affine_value(v,x) << i for i,v in enumerate(rm,1))
            by = sum(affine_value(v,y) << i for i,v in enumerate(bm,1))
            assert all(not(affine_value(r,rx) and affine_value(b,by)) for r,b in pairs)
            return (rx,by), nodes
        for side,form in enumerate(conflict):
            if form < 2:  # Constant 1 cannot be zero.
                continue
            pivot_bit = 1 << (form.bit_length() - 1)
            def sub(v):
                return v ^ form if v & pivot_bit else v
            if side == 0:
                stack.append(([(sub(r),b) for r,b in equations],list(map(sub,rm)),bm))
            else:
                stack.append(([(r,sub(b)) for r,b in equations],rm,list(map(sub,bm))))
    return None, nodes
```

</details>

<details><summary>pr57-Kernel-R-increment-08-repair-check.py</summary>

```python
from itertools import product
def switch(phi,n):
    s=n+1; p=n+2; q=n+3
    out=[]
    for i,(l1,l2,l3) in enumerate(phi):
        t=n+4+i
        out.extend([(-s,l1,t),(-t,l2,l3)])
    out.extend([(s,ap*p,aq*q) for ap,aq in product((1,-1),repeat=2)])
    return out,n+3+len(phi)
```

</details>
