# Source memory against input overlap: what existing data say

This is a literature check (web search; abstracts and secondary summaries only, not full texts) of the prediction made by the candidate law in `../RESULTS.md`. Citations marked [mem] were not re-checked: confirm volume and pages before quoting them.

**The prediction.**
- Source, order or authorship memory collapses sharply once input overlap passes a threshold.
- Item (content) memory is preserved.
- Pattern separation keeps the learner below the threshold.

## Partly supported, qualitatively

- **Source-monitoring framework.** Johnson, Hashtroudi & Lindsay 1993 [mem]; Ferguson, Hashtroudi & Johnson 1992; Lindsay, Johnson & Kwon 1991.
  - Source confusions grow with source similarity.
  - Multinomial models (Bayen, Murnane & Erdfelder 1996) show that similarity mainly lowers source discrimination, not item detection.
  - Only 2–3 similarity levels were tested.
- **Gist versus verbatim** (DRM; fuzzy-trace theory). Overlap keeps gist and loses verbatim and source detail. Overlap is not varied parametrically, and item false alarms also rise.
- **Rodent order memory.**
  - Gilbert, Kesner & Lee 2001 (Hippocampus 11:626): CA1 lesions impair temporal-order separation, most of all for items close in time.
  - Kesner, Gilbert & Barua 2002 [mem]: order memory is impaired while odor recognition is spared.
  - This is the cleanest "item spared, order lost" evidence. It implicates CA1, not DG.
- **DG manipulations** (McHugh et al. 2007; Clelland et al. 2009; Sahay et al. 2011 [mem]) impair discrimination of similar contexts, but not memory for a single context.

## Sharp neural or theoretical nonlinearities

- **CA3/DG versus CA1.** CA3/DG responds stepwise to input change, CA1 in a graded way (Lacy, Yassa, Stark et al. 2011, Learning & Memory 18:15).
- **Morph environments.** Wills et al. 2005 [mem]: abrupt attractor switching. Leutgeb et al. 2007 [mem].
- **Hopfield networks trained on correlated examples.** Agliari et al., arXiv:2109.00454 and arXiv:2203.01304; Fontanari 1990 [mem]. Past a critical correlation, episode basins merge into one archetype: content survives, episode identity is lost, sharply. Formally close to the prediction, but never mapped onto source memory.

## Counter-evidence

- **Overlap can help order memory:** order is better within a shared context (DuBrow & Davachi 2013).
- **Item and source often fall together** in patients with medial temporal lobe damage.
- **No threshold where one was looked for:**
  - MST lure functions fall steadily, with no step;
  - source ROCs favor continuous models (DeCarlo 2003; Hautus et al. 2008).

## Verdict

- **Item preserved, source lost:** partly supported, qualitatively.
- **A sharp threshold:** untested in behavior. Apparently a new, testable prediction.
- **Pattern separation protects source:** supported indirectly.
- **Best test:** the Mnemonic Similarity Task with an added source judgment, crossed with its 5 lure-similarity bins.
  - Fit a sigmoid against a linear model for source accuracy, with item hits as the control.
  - Predict a lower threshold in DG-impaired groups (older adults, MCI).
- **Fastest check on existing data:** re-analyze rodent temporal-order separation data for a step-like rather than graded lag function.
